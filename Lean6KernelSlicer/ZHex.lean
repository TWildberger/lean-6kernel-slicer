import Lean

/-!
# Standalone Zero-Run-Compressed Hex (`ZHex`) Decoder & Elaborators (`Lean 4.36.0`)

Pure-kernel (`List Char`, `rfl`-reducible) and fast elaboration-time (`ByteArray`) decoders for
zero-run-compressed ASCII hex strings (`0` axioms, `0` `native_decide`), expanding compressed
payloads directly into raw kernel `Expr.lit (.natVal n)` literals and `List Nat` /
`List (List Nat)` constructor chains.

Alphabet:
- `'0'..'9'` (`48..57`), `'a'..'f'` (`97..102`): literal 4-bit hex nibble (`0..15`)
- `'G'..'V'` (`71..86`): base-16 digit (`0..15`) of a consecutive `'0'`-nibble run length `z ≥ 2`
- `','` (`44`): element separator inside `List Nat`
- `';'` (`59`): block separator inside `List (List Nat)`
- `'!'` (`33`): empty inner list `([] : List Nat)` inside `zhex_blocks`
-/

namespace Lean6KernelSlicer.ZHex

@[inline] def isHexNibCode (c : Nat) : Bool :=
  (Nat.ble 48 c && Nat.ble c 57) || (Nat.ble 97 c && Nat.ble c 102)

@[inline] def isZRunCode (c : Nat) : Bool :=
  Nat.ble 71 c && Nat.ble c 86

@[inline] def hexNibValCode (c : Nat) : Nat :=
  if Nat.ble c 57 then c - 48 else c - 87

/-- Pure-kernel `rfl`-reducible `ZHex` token decoder with strict canonicality checks:
rejects empty tokens, out-of-alphabet characters, leading `'G'` (`zrun = 0`), and zero-runs `< 2`. -/
def decodeZHexCharsAux : List Char → Bool → Nat → Nat → Except String Nat
  | [], false, _, acc => .ok acc
  | [], true, zrun, acc =>
      if Nat.blt zrun 2 then .error "non-canonical ZHex zero-run of length < 2"
      else .ok (acc <<< (zrun * 4))
  | ch :: rest, inRun, zrun, acc =>
      let c := ch.toNat
      if isZRunCode c then
        let d := c - 71
        if !inRun && d == 0 then
          .error "non-canonical leading 'G' in ZHex zero-run"
        else
          decodeZHexCharsAux rest true (zrun * 16 + d) acc
      else if isHexNibCode c then
        let nib := hexNibValCode c
        if inRun then
          if Nat.blt zrun 2 then
            .error "non-canonical ZHex zero-run of length < 2"
          else
            let acc1 := acc <<< (zrun * 4)
            decodeZHexCharsAux rest false 0 (acc1 * 16 + nib)
        else
          decodeZHexCharsAux rest false 0 (acc * 16 + nib)
      else
        .error "invalid ZHex character"

def decodeZHexCharsChecked (cs : List Char) : Except String Nat :=
  match cs with
  | [] => .error "empty ZHex token"
  | _ => decodeZHexCharsAux cs false 0 0

def decodeZHexStringChecked (s : String) : Except String Nat :=
  decodeZHexCharsChecked s.toList

def splitCharsOn (sep : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
      if c == sep then
        [] :: splitCharsOn sep cs
      else
        match splitCharsOn sep cs with
        | [] => [[c]]
        | h :: t => (c :: h) :: t

def decodeZHexSegments : List (List Char) → Except String (List Nat)
  | [] => .ok []
  | seg :: rest =>
      match decodeZHexCharsChecked seg with
      | .error e => .error e
      | .ok v =>
          match decodeZHexSegments rest with
          | .error e => .error e
          | .ok vs => .ok (v :: vs)

def decodeZHexListCharsChecked (cs : List Char) : Except String (List Nat) :=
  match cs with
  | [] => .error "empty ZHex list string (use '!' for empty block)"
  | ['!'] => .ok []
  | _ => decodeZHexSegments (splitCharsOn ',' cs)

def decodeZHexListChecked (s : String) : Except String (List Nat) :=
  decodeZHexListCharsChecked s.toList

def decodeZHexBlockSegments : List (List Char) → Except String (List (List Nat))
  | [] => .ok []
  | blk :: rest =>
      match decodeZHexListCharsChecked blk with
      | .error e => .error e
      | .ok row =>
          match decodeZHexBlockSegments rest with
          | .error e => .error e
          | .ok rows => .ok (row :: rows)

def decodeZHexBlocksChecked (s : String) : Except String (List (List Nat)) :=
  match s.toList with
  | [] => .ok []
  | cs => decodeZHexBlockSegments (splitCharsOn ';' cs)

open Lean Elab Term

def buildCheckedNatListExpr (s : String) (nilE consC : Expr) : TermElabM Expr := do
  match decodeZHexListChecked s with
  | .error msg => throwError s!"ZHex decode error: {msg}"
  | .ok xs =>
    let arr := xs.toArray
    let mut acc := nilE
    let mut idx := arr.size
    while idx > 0 do
      idx := idx - 1
      acc := mkApp2 consC (mkNatLit arr[idx]!) acc
    return acc

elab "zrn " s:str : term => do
  match decodeZHexStringChecked s.getString with
  | .error msg => throwErrorAt s s!"ZHex decode error: {msg}"
  | .ok n => return mkNatLit n

elab "zhex_list " s:str : term => do
  let natTy := Lean.mkConst ``Nat
  let nilE := mkApp (Lean.mkConst ``List.nil [0]) natTy
  let consC := mkApp (Lean.mkConst ``List.cons [0]) natTy
  buildCheckedNatListExpr s.getString nilE consC

elab "zhex_blocks " s:str : term => do
  match decodeZHexBlocksChecked s.getString with
  | .error msg => throwErrorAt s s!"ZHex decode error: {msg}"
  | .ok blks =>
    let natTy := Lean.mkConst ``Nat
    let listNatTy := mkApp (Lean.mkConst ``List [0]) natTy
    let nilInner := mkApp (Lean.mkConst ``List.nil [0]) natTy
    let consInner := mkApp (Lean.mkConst ``List.cons [0]) natTy
    let nilOuter := mkApp (Lean.mkConst ``List.nil [0]) listNatTy
    let consOuter := mkApp (Lean.mkConst ``List.cons [0]) listNatTy
    let blkArr := blks.toArray
    let mut outerAcc := nilOuter
    let mut bi := blkArr.size
    while bi > 0 do
      bi := bi - 1
      let rowArr := blkArr[bi]!.toArray
      let mut innerAcc := nilInner
      let mut idx := rowArr.size
      while idx > 0 do
        idx := idx - 1
        innerAcc := mkApp2 consInner (mkNatLit rowArr[idx]!) innerAcc
      outerAcc := mkApp2 consOuter innerAcc outerAcc
    return outerAcc

end Lean6KernelSlicer.ZHex
