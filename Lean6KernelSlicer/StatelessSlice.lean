import Lean

/-!
# Stateless Lemma-Boundary Witness Slicing (`Lean 4.36.0`)

Splits long pure-kernel state-transition witness lists `ws : List Nat` into stateless intermediate
checkpoint lemmas (`∃ seg : List Nat, foldStepNat step seg st_i = some st_{i+1}`) verified directly
by Lean's logical kernel (`addDecl` under `withExporting true`), keeping raw witness lists inside
`.olean.private` with `#print axioms` = `[]` (`0` axioms, `0` `native_decide`) and composing into
the **exact same exported theorem statement** as an unsliced monolithic proof.
-/

namespace Lean6KernelSlicer.StatelessSlice

/-- Tail-recursive transition evaluator over `List Nat` on state type `σ`. -/
def foldStepNat {σ : Type} (step : Nat → σ → Option σ) : List Nat → σ → Option σ
  | [], st => some st
  | w :: ws, st =>
    match step w st with
    | none => none
    | some st' => foldStepNat step ws st'

theorem foldStepNat_append {σ : Type} (step : Nat → σ → Option σ) :
    ∀ (xs ys : List Nat) (st0 st1 st2 : σ),
      foldStepNat step xs st0 = some st1 →
      foldStepNat step ys st1 = some st2 →
      foldStepNat step (xs ++ ys) st0 = some st2
  | [], ys, st0, st1, st2, h1, h2 => by
      change some st0 = some st1 at h1
      injection h1 with heq
      subst heq
      exact h2
  | x :: xs, ys, st0, st1, st2, h1, h2 => by
      simp only [List.cons_append, foldStepNat] at h1 ⊢
      cases hx : step x st0 with
      | none =>
          rw [hx] at h1
          contradiction
      | some stMid =>
          rw [hx] at h1
          exact foldStepNat_append step xs ys stMid st1 st2 h1 h2

/-- Exported witness-erased transition contract: identical statement whether discharged by a single
monolithic witness list or by a chain of stateless slice lemmas. -/
def SliceTransitionVerified {σ : Type} (step : Nat → σ → Option σ) (st0 st1 : σ) : Prop :=
  ∃ ws : List Nat, foldStepNat step ws st0 = some st1

theorem sliceTransitionVerified_refl {σ : Type} (step : Nat → σ → Option σ) (st : σ) :
    SliceTransitionVerified step st st :=
  ⟨[], rfl⟩

theorem sliceTransitionVerified_trans {σ : Type} {step : Nat → σ → Option σ} {st0 st1 st2 : σ}
    (h01 : SliceTransitionVerified step st0 st1)
    (h12 : SliceTransitionVerified step st1 st2) :
    SliceTransitionVerified step st0 st2 := by
  rcases h01 with ⟨ws1, h1⟩
  rcases h12 with ⟨ws2, h2⟩
  exact ⟨ws1 ++ ws2, foldStepNat_append step ws1 ws2 st0 st1 st2 h1 h2⟩

end Lean6KernelSlicer.StatelessSlice

namespace Lean6KernelSlicer.StatelessSlice

open Lean Elab Command Term Meta

/-- Submit `theorem <id> : SliceTransitionVerified <step> <st0> <st1>` directly to Lean's kernel via
`@Eq.refl (Option <StateTy>) (some <st1>)` under `withExporting true`, keeping the witness list `ws`
strictly private to `.olean.private` with `#print axioms` = `[]`. -/
elab "kernel_exists_nat_slice " id:ident " @ " stateStx:term " : "
    stepStx:term " | " st0Stx:term " => " st1Stx:term " := " wsStx:term : command => do
  let natTy := Lean.mkConst ``Nat
  let listNatTy := mkApp (Lean.mkConst ``List [0]) natTy
  let (stateTy, stepE, st0E, st1E, wsE) ← liftTermElabM do
    let sTy ← elabType stateStx
    let optStateTy := mkApp (Lean.mkConst ``Option [0]) sTy
    let stepTy := Lean.mkForall `_ .default natTy (Lean.mkForall `_ .default sTy optStateTy)
    let step ← elabTerm stepStx (some stepTy)
    let st0 ← elabTerm st0Stx (some sTy)
    let st1 ← elabTerm st1Stx (some sTy)
    let ws ← elabTerm wsStx (some listNatTy)
    synthesizeSyntheticMVarsNoPostponing
    pure (← instantiateMVars sTy, ← instantiateMVars step,
          ← instantiateMVars st0, ← instantiateMVars st1, ← instantiateMVars ws)
  let optStateTy := mkApp (Lean.mkConst ``Option [0]) stateTy
  let declName := (← getCurrNamespace) ++ id.getId
  let someSt1 := mkApp2 (Lean.mkConst ``Option.some [0]) stateTy st1E
  let lhsBVar := mkApp4 (Lean.mkConst ``foldStepNat) stateTy stepE (Lean.mkBVar 0) st0E
  let predLam := Lean.mkLambda `ws .default listNatTy
    (mkApp3 (Lean.mkConst ``Eq [1]) optStateTy lhsBVar someSt1)
  let thmType := mkApp4 (Lean.mkConst ``SliceTransitionVerified) stateTy stepE st0E st1E
  let reflSome := mkApp2 (Lean.mkConst ``Eq.refl [1]) optStateTy someSt1
  let thmVal := mkApp4 (Lean.mkConst ``Exists.intro [1]) listNatTy predLam wsE reflSome
  liftCoreM <| withExporting (isExporting := true) do
    addDecl (.thmDecl {
      name := declName
      levelParams := []
      type := thmType
      value := thmVal
    })

end Lean6KernelSlicer.StatelessSlice
