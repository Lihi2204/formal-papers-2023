module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathaniel Virgo, "Unifilar Machines and the
   Adjoint Structure of Bayesian Filtering", arXiv:2305.02826 (v2),
   https://arxiv.org/abs/2305.02826, DOI: https://doi.org/10.4204/EPTCS.397.18. Original paper
   copyright (c) 2023 Nathaniel Virgo, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic
public import Papers.arxiv_2305_02826.DistCategory
public import Papers.arxiv_2305_02826.Machines

/-!
# Controlled Stochastic Processes and Terminal Transducer Objects in `Dist`

Controlled stochastic processes (on canonical right-nested monoidal powers `TauCeti.tensorPow`
reused from `TauCeti`), terminal unifilar comb and Mealy transducer objects in `Dist`, the
empty-input sharpness counterexample and repair, and convex mixtures of transducers (Section 3 and
Appendix A.5 of Nathaniel Virgo, *Unifilar Machines and the Adjoint Structure of Bayesian
Filtering*, `arXiv:2305.02826v2`), formalized under standard Lean axioms.

## Main declarations

* `discardLast`, `OutputFirstCSP`, `InputFirstCSP`: latest-step discard on `TauCeti.tensorPow`
  (reused from `TauCeti`) and output-first / input-first controlled stochastic processes.
* `OutputFirstCSP.condUpdate`, `transducerUnifilarCombDist`, `CombMachine.runDist`,
  `CombMachine.behaviourDist`, `transducerUnifilarCombDist_behaviourDist`,
  `isTerminalTransducerCombDist`: Bayesian conditional update `p^{i, o}`, transducer comb machine
  `(T, ω)`, `n`-step execution, transducer identity, and terminality when `I` is nonempty.
* `nontrivial_outputFirstCSP_empty_bool`, `isEmpty_isTerminal_transducerComb_empty_bool`,
  `unitTerminalUnifilarCombDist`, `isTerminalUnitUnifilarCombDist`: empty-input sharpness
  counterexample on `Dist.of Empty`, `Dist.of Bool` and one-state terminal repair.
* `InputFirstCSP.condUpdate`, `transducerUnifilarMealyDist`, `isTerminalTransducerMealyDist`:
  unconditional terminal unifilar Mealy transducer object in `Dist`.
* `OutputFirstCSP.mixture`, `bayesianFilterTransducerCombDist`,
  `bayesianFilterTransducerCombDist_components`, `mixtureHomComb`,
  `terminalFrom_bayesianFilterTransducerCombDist`: convex mixture via `iConvexComb` and Bayesian
  filter intertwining.

## Source correspondence

* `act2023.tex` (`arXiv:2305.02826v2`, Section 3 and Appendix A.5):
  - Controlled stochastic processes (`act2023.tex`, Definition 3.1, Eq. `(27)`, lines 2241–2284):
    `discardLast`, `OutputFirstCSP`, `InputFirstCSP` (reusing `TauCeti.tensorPow`).
  - Terminal unifilar comb transducer in `Dist` (`act2023.tex`, Proposition 3.2
    `\label{dist-has-all-transducers-proposition}`, conditional update `p^{i, o}` Eq. `(28)` and
    behaviour diagram Eq. `(29)`, plus Appendix A.5 `\label{dist-has-all-transducers}`, `n`-step
    comb execution Eq. `(43)`, transducer identity `\label{transducer-identity}` Eq. `(44)`, and
    inductive uniqueness Eq. `(45)`): `OutputFirstCSP.condUpdate`,
    `OutputFirstCSP.prob_condUpdate_of_pos`, `transducerUnifilarCombDist`, `CombMachine.runDist`,
    `CombMachine.behaviourDist`, `CombMachine.Hom.runDist_eq`,
    `transducerUnifilarCombDist_behaviourDist`, `isTerminalTransducerCombDist`.
  - Unconditional Mealy transducer object (`act2023.tex`, Section 3, line 2359):
    `InputFirstCSP.condUpdate`, `transducerUnifilarMealyDist`, `isTerminalTransducerMealyDist`.
  - Convex mixtures of transducers and Bayesian filtering (`act2023.tex`, Section 3,
    lines 2365–2371): `OutputFirstCSP.mixture`, `instConvexSpaceOutputFirstCSPDist`,
    `bayesianFilterTransducerCombDist`, `bayesianFilterTransducerCombDist_components`,
    `mixtureHomComb`, `terminalFrom_bayesianFilterTransducerCombDist`.

## Formalization notes

* Proposition 3.2 and Appendix A.5 require `[Nonempty (Kleisli.of I)]`: when
  `I = Dist.of Empty` and `O = Dist.of Bool`, `transducerUnifilarCombDist I O` is not terminal
  (`isEmpty_isTerminal_transducerComb_empty_bool`), whereas `unitTerminalUnifilarCombDist I O` is
  terminal (`isTerminalUnitUnifilarCombDist`; `Papers/arxiv_2305_02826/README.md` under
  `## Formalization Notes`).
-/

@[expose] public noncomputable section

universe v u
namespace Papers.arxiv_2305_02826
open CategoryTheory CategoryTheory.MarkovCategory MonoidalCategory CopyDiscardCategory ComonObj
open PaperLib.CategoryTheory.MarkovCategory
  BraidedCategory Convexity TauCeti

/-! ### 1. Controlled stochastic processes in a Markov category -/

section CSP

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory.{v} C]

/-- Discard the latest (innermost) factor of `tensorPow X (n + 1)`. -/
def discardLast (X : C) : (n : ℕ) → tensorPow X (n + 1) ⟶ tensorPow X n
  | 0 => ε[X ⊗ 𝟙_ C] | n + 1 => 𝟙 X ⊗ₘ discardLast X n

@[simp] theorem discardLast_zero (X : C) : discardLast X 0 = ε[X ⊗ 𝟙_ C] := rfl
@[simp] theorem discardLast_succ (X : C) (n : ℕ) :
    discardLast X (n + 1) = 𝟙 X ⊗ₘ discardLast X n := rfl
private theorem eq_discard_of_unit {A : C} (f : A ⟶ 𝟙_ C) : f = ε[A] :=
  ((Category.comp_id f).symm.trans (congr_arg (f ≫ ·) discard_unit.symm)).trans (discard_natural f)

variable (C) in
/-- Output-first controlled stochastic process in `C` with input `I` and output `O`. -/
@[ext] structure OutputFirstCSP (I O : C) where
  /-- The `(n + 1)`-output process `p_{n+1} : tensorPow I n ⟶ tensorPow O (n + 1)`. -/
  proc (n : ℕ) : tensorPow I n ⟶ tensorPow O (n + 1)
  /-- Causality condition: discarding the latest output equals discarding the latest input. -/
  causal (n : ℕ) : proc (n + 1) ≫ discardLast O (n + 1) = discardLast I n ≫ proc n

/-- Time-`0` output marginal of `p.proc n` factors through `p.proc 0` independently of inputs. -/
theorem OutputFirstCSP.marginalFst_proc {I O : C} (p : OutputFirstCSP C I O) :
    ∀ n : ℕ, marginalFst (p.proc n) = ε[tensorPow I n] ≫ marginalFst (p.proc 0)
  | 0 => by change _ = ε[𝟙_ C] ≫ _; rw [discard_unit, Category.id_comp]
  | n + 1 => by
      have h1 := (marginalFst_comp_tensorHom (p.proc (n + 1)) (𝟙 O) (discardLast O n)).symm
      rw [Category.comp_id, ← discardLast_succ, p.causal n, marginalFst_comp,
        p.marginalFst_proc n, ← Category.assoc, discard_natural] at h1; exact h1

variable (C) in
/-- Input-first controlled stochastic process in `C` with input `I` and output `O`. -/
@[ext] structure InputFirstCSP (I O : C) where
  /-- The `n`-step input-first process `tensorPow I n ⟶ tensorPow O n`. -/
  proc (n : ℕ) : tensorPow I n ⟶ tensorPow O n
  /-- Latest-step causality for input-first processes. -/
  causal (n : ℕ) : proc (n + 1) ≫ discardLast O n = discardLast I n ≫ proc n

/-- At `n = 0`, semicartesianness forces `p.proc 0 = 𝟙 (𝟙_ C)`. -/
@[simp] theorem InputFirstCSP.proc_zero {I O : C} (p : InputFirstCSP C I O) : p.proc 0 = 𝟙 (𝟙_ C) :=
  (eq_discard_of_unit (p.proc 0)).trans discard_unit

/-- Time-`1` output marginal of `p.proc (n + 1)` depends only on the first input via `p.proc 1`. -/
theorem InputFirstCSP.marginalFst_proc_succ {I O : C} (p : InputFirstCSP C I O) :
    ∀ n : ℕ, marginalFst (p.proc (n + 1)) = (𝟙 I ⊗ₘ ε[tensorPow I n]) ≫ marginalFst (p.proc 1)
  | 0 => by change _ = (𝟙 I ⊗ₘ ε[𝟙_ C]) ≫ _; rw [discard_unit, id_tensorHom_id, Category.id_comp]
  | n + 1 => by
      have h1 := (marginalFst_comp_tensorHom (p.proc (n + 2)) (𝟙 O) (discardLast O n)).symm
      rw [Category.comp_id, ← discardLast_succ, p.causal (n + 1), discardLast_succ,
        marginalFst_comp, p.marginalFst_proc_succ n, ← Category.assoc,
        tensorHom_comp_tensorHom, Category.id_comp, discard_natural] at h1; exact h1
end CSP

/-! ### 2. `Dist` conditioning and deterministic-update lemmas -/

private theorem map_stdSimplexBind {X Y Z : Type*} (w : StdSimplex ℝ X) (k : X → StdSimplex ℝ Y)
    (φ : Y → Z) : (stdSimplexBind w k).map φ = stdSimplexBind w (fun x ↦ (k x).map φ) := by
  change (w.map k).sConvexComb.map φ = _; rw [StdSimplex.map_sConvexComb, StdSimplex.map_map]; rfl

private theorem weights_map_graph {X Y : Type*} (w : StdSimplex ℝ X) (g : X → Y) (x : X) (y : Y) :
    (w.map (fun x' ↦ (x', g x'))).weights (x, y) = w.weights x * Finsupp.single (g x) 1 y := by
  classical
  have hinj : Function.Injective (fun x' : X ↦ (x', g x')) := fun _ _ h ↦ congr_arg Prod.fst h
  rw [StdSimplex.weights_map]
  by_cases hy : y = g x
  · subst hy; rw [show (x, g x) = (fun x' ↦ (x', g x')) x from rfl,
      Finsupp.mapDomain_apply_of_injective hinj]; simp
  · have hnot : (x, y) ∉ Set.range (fun x' ↦ (x', g x')) := by
      rintro ⟨x', hx'⟩; cases congr_arg Prod.fst hx'; exact hy (congr_arg Prod.snd hx').symm
    rw [Finsupp.mapDomain_of_notMem_range _ _ hnot]; simp [show g x ≠ y from fun h ↦ hy h.symm]

private def dropLastFn (X : Dist.{u}) :
    (n : ℕ) → Kleisli.of (tensorPow X (n + 1)) → Kleisli.of (tensorPow X n)
  | 0 => fun _ ↦ PUnit.unit | n + 1 => Prod.map id (dropLastFn X n)
private theorem discardLast_dist_eq (X : Dist.{u}) :
    ∀ n : ℕ, discardLast X n = Dist.detMk (dropLastFn X n)
  | 0 => (eq_discard_of_unit (discardLast X 0)).trans (discard_dist_eq (tensorPow X 1))
  | n + 1 => by
      rw [discardLast_succ, discardLast_dist_eq X n, ← Dist.detMk_id X, detMk_tensorHom_detMk]; rfl
private theorem causal_of_dropLast {I O : Dist.{u}} {n m : ℕ}
    (f : tensorPow I (n + 1) ⟶ tensorPow O (m + 1)) (g : tensorPow I n ⟶ tensorPow O m)
    (h : ∀ is, (f.of is).map (dropLastFn O m) = g.of (dropLastFn I n is)) :
    f ≫ discardLast O m = discardLast I n ≫ g := by
  rw [discardLast_dist_eq O m, discardLast_dist_eq I n, Dist.comp_detMk, Dist.detMk_comp]
  exact Dist.hom_ext_apply h
private theorem isDeterministicGiven_map_pair {A X Y : Dist.{u}}
    (w : Kleisli.of A → StdSimplex ℝ (Kleisli.of X))
    (φ : Kleisli.of A → Kleisli.of X → Kleisli.of Y) :
    IsDeterministicGiven (Dist.homMk (B := X ⊗ Y) (fun a ↦ (w a).map (fun x ↦ (x, φ a x)))) := by
  let f : A ⟶ X ⊗ Y := Dist.homMk (fun a ↦ (w a).map (fun x ↦ (x, φ a x)))
  have hmarg : ∀ a : Kleisli.of A, (marginalFst f).of a = w a := fun a ↦ by
    rw [marginalFst_dist_of]; exact (StdSimplex.map_map (w a) _ _).trans (StdSimplex.map_id (w a))
  have hc : IsConditional f (Dist.detMk (fun xa ↦ φ xa.2 xa.1)) := by
    rw [isConditional_dist_iff]; intro a x y
    change ((marginalFst f).of a).weights x * _ = ((w a).map (fun x' ↦ (x', φ a x'))).weights (x, y)
    rw [hmarg a, Dist.prob_detMk]; exact (weights_map_graph (w a) (φ a) x y).symm
  exact hc.isDeterministicGiven_of_deterministic
private theorem exists_map_eq_of_isDeterministicGiven {A O S : Dist.{u}} (step : A ⟶ O ⊗ S)
    (hd : IsDeterministicGiven step) :
    ∃ φ : Kleisli.of O → Kleisli.of A → Kleisli.of S,
      ∀ a : Kleisli.of A, step.of a = ((marginalFst step).of a).map (fun o ↦ (o, φ o a)) := by
  classical
  have hd' := (isDeterministicGiven_dist_iff step).mp hd
  let φ : Kleisli.of O → Kleisli.of A → Kleisli.of S := fun o a ↦
    if hm : 0 < Dist.prob (marginalFst step) a o then (hd' a o hm).choose
    else (step.of a).support_weights_nonempty.choose.2
  have hc : IsConditional step (Dist.detMk (fun oa ↦ φ oa.1 oa.2)) := by
    rw [isConditional_dist_iff]; intro a o s'
    by_cases hm : 0 < Dist.prob (marginalFst step) a o
    · rw [Dist.prob_detMk, show φ o a = (hd' a o hm).choose by simp [φ, hm],
        (hd' a o hm).choose_spec s']
      by_cases hEq : s' = (hd' a o hm).choose <;> simp [hEq]
    · have h0 := le_antisymm (not_lt.mp hm) (Dist.prob_nonneg (marginalFst step) a o)
      rw [h0, zero_mul, prob_eq_zero_of_marginalFst_prob_eq_zero step h0 s']
  refine ⟨φ, fun a ↦ StdSimplex.ext <| Finsupp.ext fun z ↦ ?_⟩
  change Dist.prob step a (z.1, z.2) =
    (((marginalFst step).of a).map (fun o ↦ (o, φ o a))).weights (z.1, z.2)
  rw [← (isConditional_dist_iff step _).mp hc a z.1 z.2, Dist.prob_detMk]
  exact (weights_map_graph ((marginalFst step).of a) (fun o ↦ φ o a) z.1 z.2).symm
private theorem distCondSlice_bind_pair {A O Z : Dist.{u}}
    (w : Kleisli.of A → StdSimplex ℝ (Kleisli.of O))
    (k : Kleisli.of A → Kleisli.of O → StdSimplex ℝ (Kleisli.of Z)) (a : Kleisli.of A)
    {o : Kleisli.of O} (ho : 0 < (w a).weights o) :
    distCondSlice (Dist.homMk (B := O ⊗ Z)
      (fun a' ↦ stdSimplexBind (w a') (fun o' ↦ (k a' o').map (o', ·)))) a o = k a o := by
  classical
  let f : A ⟶ O ⊗ Z := Dist.homMk (fun a' ↦ stdSimplexBind (w a') (fun o' ↦ (k a' o').map (o', ·)))
  let g : A ⟶ O ⊗ distObj Z := Dist.homMk (fun a' ↦ (w a').map (fun o' ↦ (o', k a' o')))
  have hg_samp : g ≫ (𝟙 O ⊗ₘ samp Z) = f := by
    rw [id_tensorHom]; refine Dist.hom_ext_apply fun a' ↦ ?_
    rw [Dist.comp_of_apply]; exact stdSimplexBind_map (w a') _ _
  have hval := congr_arg (fun m ↦ Dist.prob m a (o, k a o))
    (distCondDist_unique g (isDeterministicGiven_map_pair w k) hg_samp)
  have hg_prob : Dist.prob g a (o, k a o) = (w a).weights o := by
    change ((w a).map (fun o' ↦ (o', k a o'))).weights (o, k a o) = _; rw [weights_map_graph]; simp
  rw [hg_prob, prob_distCondDist f a o (k a o), Finsupp.single_apply] at hval; by_contra hne
  simp only [show ¬ distCondSlice f a o = k a o from fun h ↦ hne h, ↓reduceIte] at hval
  exact ho.ne' hval
private lemma stdSimplexBind_pair_eq_of_condSlice {A O Z : Dist.{u}} (f : A ⟶ O ⊗ Z)
    (a : Kleisli.of A) (w : StdSimplex ℝ (Kleisli.of O)) (hw : (marginalFst f).of a = w)
    (k : Kleisli.of O → StdSimplex ℝ (Kleisli.of Z))
    (hk : ∀ o : Kleisli.of O, 0 < w.weights o → k o = distCondSlice f a o) :
    stdSimplexBind w (fun o ↦ (k o).map (o, ·)) = f.of a := by
  have hcongr : w.iConvexComb (fun o ↦ (k o).map (o, ·)) =
      w.iConvexComb (fun o ↦ (distCondSlice f a o).map (o, ·)) :=
    Convexity.iConvexComb_congr fun o ho ↦ by
      rw [hk o (lt_of_le_of_ne (w.weights_nonneg o) (Ne.symm ho))]
  have hsamp := congr_arg (fun m : A ⟶ O ⊗ Z ↦ m.of a) (distCondDist_comp_samp f)
  have hbind : (distCondDist f ≫ (𝟙 O ⊗ₘ samp Z)).of a =
      stdSimplexBind ((marginalFst f).of a) (fun o ↦ (distCondSlice f a o).map (o, ·)) := by
    rw [id_tensorHom, Dist.comp_of_apply]; exact stdSimplexBind_map ((marginalFst f).of a) _ _
  change w.iConvexComb (fun o ↦ (k o).map (o, ·)) = f.of a
  rw [hcongr, ← hw]; exact hbind.symm.trans hsamp
private theorem distCondSlice_comp_detMk {A X Y Z : Dist.{u}} (f : A ⟶ X ⊗ Y)
    (ψ : Kleisli.of Y → Kleisli.of Z) {a : Kleisli.of A} {x : Kleisli.of X}
    (hm : 0 < ((marginalFst f).of a).weights x) :
    (distCondSlice f a x).map ψ = distCondSlice (f ≫ (𝟙 X ⊗ₘ Dist.detMk ψ)) a x := by
  have hg : f ≫ (𝟙 X ⊗ₘ Dist.detMk ψ) = Dist.homMk (B := X ⊗ Z) (fun a' ↦
      stdSimplexBind ((marginalFst f).of a')
        (fun x' ↦ ((distCondSlice f a' x').map ψ).map (x', ·))) := by
    rw [← Dist.detMk_id X, detMk_tensorHom_detMk, Dist.comp_detMk]
    refine Dist.hom_ext_apply fun a' ↦ ?_
    have hb := (stdSimplexBind_pair_eq_of_condSlice f a' ((marginalFst f).of a') rfl _
      fun _ _ ↦ rfl).symm
    change (f.of a').map (Prod.map id ψ) = _; rw [hb, map_stdSimplexBind]
    refine congr_arg (stdSimplexBind ((marginalFst f).of a')) (funext fun x' ↦ ?_)
    rw [StdSimplex.map_map, StdSimplex.map_map]; rfl
  rw [hg]; exact (distCondSlice_bind_pair (fun a' ↦ (marginalFst f).of a')
    (fun a' x' ↦ (distCondSlice f a' x').map ψ) a hm).symm

/-! ### 3. Terminal unifilar comb transducer in `Dist` -/

/-- Time-`0` output distribution `p_1(o)` of an output-first CSP in `Dist.{u}`. -/
def OutputFirstCSP.initDist {I O : Dist.{u}} (p : OutputFirstCSP Dist.{u} I O) :
    StdSimplex ℝ (Kleisli.of O) := (marginalFst (p.proc 0)).of PUnit.unit
/-- Every stage `p.proc n` of an output-first CSP in `Dist.{u}` has first marginal `p.initDist`. -/
theorem OutputFirstCSP.marginalFst_proc_of {I O : Dist.{u}} (p : OutputFirstCSP Dist.{u} I O)
    (n : ℕ) (is : Kleisli.of (tensorPow I n)) :
    (marginalFst (p.proc n)).of is = p.initDist := by
  rw [p.marginalFst_proc n, discard_dist_eq, Dist.detMk_comp]; rfl

private lemma distCondSlice_eq_of_of_eq {A B X Y : Dist.{u}} (f : A ⟶ X ⊗ Y) (g : B ⟶ X ⊗ Y)
    {a : Kleisli.of A} {b : Kleisli.of B} {x : Kleisli.of X}
    (hab : f.of a = g.of b) (hm : 0 < Dist.prob (marginalFst g) b x) :
    distCondSlice f a x = distCondSlice g b x := by
  have hmf : (marginalFst f).of a = (marginalFst g).of b := by
    rw [marginalFst_dist_of, marginalFst_dist_of, hab]
  have hm' : 0 < Dist.prob (marginalFst f) a x := by
    change 0 < ((marginalFst f).of a).weights x
    rw [hmf]; exact hm
  refine StdSimplex.ext <| Finsupp.ext fun y ↦ ?_
  rw [weights_distCondSlice_of_pos f hm' y, weights_distCondSlice_of_pos g hm y]
  change (f.of a).weights (x, y) / ((marginalFst f).of a).weights x =
    (g.of b).weights (x, y) / ((marginalFst g).of b).weights x
  rw [hab, hmf]

/-- Bayesian conditional update `p^{i, o}` of an output-first CSP in `Dist.{u}` given `(i, o)`. -/
def OutputFirstCSP.condUpdate {I O : Dist.{u}} (p : OutputFirstCSP Dist.{u} I O)
    (i : Kleisli.of I) (o : Kleisli.of O) : OutputFirstCSP Dist.{u} I O where
  proc n := if 0 < p.initDist.weights o then
    Dist.homMk (fun is ↦ distCondSlice (p.proc (n + 1)) (i, is) o) else p.proc n
  causal n := by
    by_cases hm : 0 < p.initDist.weights o <;> simp only [hm, ↓reduceIte]
    · refine causal_of_dropLast _ _ fun is ↦ ?_
      have hm' : 0 < ((marginalFst (p.proc (n + 2))).of (i, is)).weights o := by
        rw [p.marginalFst_proc_of (n + 2) (i, is)]; exact hm
      change (distCondSlice (p.proc (n + 2)) (i, is) o).map (dropLastFn O (n + 1)) = _
      rw [distCondSlice_comp_detMk (p.proc (n + 2)) (dropLastFn O (n + 1)) hm',
        ← discardLast_dist_eq O (n + 1), ← discardLast_succ, p.causal (n + 1),
        discardLast_dist_eq I (n + 1), Dist.detMk_comp]
      have hm₁ : 0 < Dist.prob (marginalFst (p.proc (n + 1))) (i, dropLastFn I n is) o := by
        change 0 < ((marginalFst (p.proc (n + 1))).of (i, dropLastFn I n is)).weights o
        rw [p.marginalFst_proc_of (n + 1)]; exact hm
      exact distCondSlice_eq_of_of_eq _ (p.proc (n + 1)) rfl hm₁
    · exact p.causal n

/-- Explicit transition-probability formula for `OutputFirstCSP.condUpdate` when
`0 < p.initDist.weights o`. -/
theorem OutputFirstCSP.prob_condUpdate_of_pos {I O : Dist.{u}} (p : OutputFirstCSP Dist.{u} I O)
    (i : Kleisli.of I) {o : Kleisli.of O} (hm : 0 < p.initDist.weights o) (n : ℕ)
    (is : Kleisli.of (tensorPow I n)) (os : Kleisli.of (tensorPow O (n + 1))) :
    Dist.prob ((p.condUpdate i o).proc n) is os =
      Dist.prob (p.proc (n + 1)) (i, is) (o, os) / p.initDist.weights o := by
  have hm_eq : Dist.prob (marginalFst (p.proc (n + 1))) (i, is) o = p.initDist.weights o :=
    congr_arg (StdSimplex.weights · o) (p.marginalFst_proc_of (n + 1) (i, is))
  dsimp only [OutputFirstCSP.condUpdate]; simp only [hm, ↓reduceIte, Dist.prob_homMk]
  rw [weights_distCondSlice_of_pos (p.proc (n + 1)) (hm_eq.symm ▸ hm) os, hm_eq]

/-- Transducer unifilar comb machine on `Dist.of (OutputFirstCSP Dist.{u} I O)`. -/
@[implicit_reducible]
def transducerUnifilarCombDist (I O : Dist.{u}) : UnifilarComb Dist.{u} I O where
  toComb := { state := Dist.of (OutputFirstCSP Dist.{u} I O)
              step := Dist.homMk (fun ip ↦ ip.2.initDist.map (fun o ↦ (o, ip.2.condUpdate ip.1 o)))
              readout := Dist.homMk OutputFirstCSP.initDist
              marginalFst_step := by
                rw [tensorHom_def, discard_dist_eq, whiskerRight_detMk, leftUnitor_hom_dist_eq,
                  Category.assoc, Dist.detMk_comp, Dist.comp_detMk]
                refine Dist.hom_ext_apply fun ip ↦ ?_; rw [marginalFst_dist_of]
                change (ip.2.initDist.map (fun o ↦ (o, ip.2.condUpdate ip.1 o))).map Prod.fst =
                  ((ip.2.initDist.map (PUnit.unit, ·)).map Prod.snd)
                rw [StdSimplex.map_map, StdSimplex.map_map] }
  isDeterministicGiven := by
    exact isDeterministicGiven_map_pair (A := I ⊗ Dist.of (OutputFirstCSP Dist.{u} I O))
      (fun ip ↦ ip.2.initDist) (fun ip o ↦ ip.2.condUpdate ip.1 o)

/-- `n`-step execution of a comb machine `M` in `Dist.{u}`. -/
def CombMachine.runDist {I O : Dist.{u}} (M : CombMachine Dist.{u} I O) :
    (n : ℕ) → tensorPow I n ⊗ M.state ⟶ tensorPow O (n + 1)
  | 0 => Dist.homMk (fun ps ↦ (M.readout.of ps.2).map (·, PUnit.unit))
  | n + 1 => Dist.homMk (fun ps ↦ stdSimplexBind (M.step.of (ps.1.1, ps.2))
      (fun os' ↦ ((M.runDist n).of (ps.1.2, os'.2)).map (os'.1, ·)))
private theorem combMachine_marginalFst_step_of {I O : Dist.{u}} (M : CombMachine Dist.{u} I O)
    (i : Kleisli.of I) (s : Kleisli.of M.state) :
    (marginalFst M.step).of (i, s) = M.readout.of s := by
  rw [M.marginalFst_step, tensorHom_def, discard_dist_eq, whiskerRight_detMk,
     leftUnitor_hom_dist_eq, Category.assoc, Dist.detMk_comp, Dist.comp_detMk]
  change (((M.readout.of s).map (PUnit.unit, ·)).map Prod.snd) = M.readout.of s
  rw [StdSimplex.map_map]; exact StdSimplex.map_id _
private theorem combMachine_runDist_causal {I O : Dist.{u}} (M : CombMachine Dist.{u} I O) :
    ∀ (n : ℕ) (is : Kleisli.of (tensorPow I (n + 1))) (s : Kleisli.of M.state),
      ((M.runDist (n + 1)).of (is, s)).map (dropLastFn O (n + 1)) =
        (M.runDist n).of (dropLastFn I n is, s)
  | 0, is, s => by
      change (stdSimplexBind (M.step.of (is.1, s))
        (fun os' ↦ ((M.readout.of os'.2).map (·, PUnit.unit)).map (os'.1, ·))).map
          (Prod.map id (fun _ ↦ PUnit.unit)) = (M.readout.of s).map (·, PUnit.unit)
      rw [map_stdSimplexBind]
      have hconst : (fun os' : Kleisli.of (O ⊗ M.state) ↦
          (((M.readout.of os'.2).map (·, PUnit.unit)).map (os'.1, ·)).map
            (Prod.map id (fun _ ↦ PUnit.unit))) =
          (fun os' ↦ StdSimplex.single (os'.1, PUnit.unit)) := funext fun os' ↦ by
        rw [StdSimplex.map_map, StdSimplex.map_map]
        exact StdSimplex.map_const (M.readout.of os'.2) (os'.1, PUnit.unit)
      rw [hconst, stdSimplexBind_comp_single, ← combMachine_marginalFst_step_of M is.1 s,
        marginalFst_dist_of, StdSimplex.map_map]; rfl
  | n + 1, is, s => by
      dsimp only [CombMachine.runDist, dropLastFn]
      change (stdSimplexBind (M.step.of (is.1, s))
        (fun os' ↦ ((M.runDist (n + 1)).of (is.2, os'.2)).map (os'.1, ·))).map
          (Prod.map id (dropLastFn O (n + 1))) = stdSimplexBind (M.step.of (is.1, s))
            (fun os' ↦ ((M.runDist n).of (dropLastFn I n is.2, os'.2)).map (os'.1, ·))
      rw [map_stdSimplexBind]
      refine congr_arg (stdSimplexBind (M.step.of (is.1, s))) (funext fun os' ↦ ?_)
      rw [StdSimplex.map_map, ← combMachine_runDist_causal M n is.2 os'.2, StdSimplex.map_map]; rfl

/-- Output-first CSP generated by state `s` of a comb machine `M` in `Dist.{u}`. -/
def CombMachine.behaviourDist {I O : Dist.{u}} (M : CombMachine Dist.{u} I O)
    (s : Kleisli.of M.state) : OutputFirstCSP Dist.{u} I O where
  proc n := Dist.homMk (fun is ↦ (M.runDist n).of (is, s))
  causal n := by exact causal_of_dropLast _ _ fun is ↦ combMachine_runDist_causal M n is s

/-- Any comb machine morphism preserving `readout` intertwines `runDist`. -/
theorem CombMachine.Hom.runDist_eq {I O : Dist.{u}} {M N : CombMachine Dist.{u} I O} (f : M ⟶ N)
    (hread : M.readout = f.hom ≫ N.readout) :
    ∀ (n : ℕ) (is : Kleisli.of (tensorPow I n)) (s : Kleisli.of M.state),
      (M.runDist n).of (is, s) = stdSimplexBind (f.hom.of s) (fun t ↦ (N.runDist n).of (is, t))
  | 0, _, s => by
      have hr := congr_arg (fun m : M.state ⟶ O ↦ m.of s) hread; rw [Dist.comp_of_apply] at hr
      change (M.readout.of s).map (·, PUnit.unit) = _; rw [hr, map_stdSimplexBind]; rfl
  | n + 1, is, s => by
      have hcomm := congr_arg (fun m : I ⊗ M.state ⟶ O ⊗ N.state ↦ m.of (is.1, s)) f.comm
      rw [id_tensorHom, id_tensorHom, Dist.comp_of_apply, Dist.comp_of_apply] at hcomm
      change stdSimplexBind (M.step.of (is.1, s)) (fun os' ↦ (f.hom.of os'.2).map (os'.1, ·)) =
        stdSimplexBind ((f.hom.of s).map (is.1, ·)) (fun it ↦ N.step.of it) at hcomm
      rw [stdSimplexBind_map] at hcomm
      change stdSimplexBind (M.step.of (is.1, s))
        (fun os' ↦ ((M.runDist n).of (is.2, os'.2)).map (os'.1, ·)) =
        stdSimplexBind (f.hom.of s) (fun t ↦ stdSimplexBind (N.step.of (is.1, t))
          (fun ot' ↦ ((N.runDist n).of (is.2, ot'.2)).map (ot'.1, ·)))
      have hstep : (fun os' : Kleisli.of (O ⊗ M.state) ↦
          ((M.runDist n).of (is.2, os'.2)).map (os'.1, ·)) =
          (fun os' ↦ stdSimplexBind ((f.hom.of os'.2).map (os'.1, ·))
            (fun ot' ↦ ((N.runDist n).of (is.2, ot'.2)).map (ot'.1, ·))) := by
        ext os' y; rw [f.runDist_eq hread n is.2 os'.2, map_stdSimplexBind, stdSimplexBind_map]
      rw [hstep, ← stdSimplexBind_assoc, hcomm, stdSimplexBind_assoc]; rfl

/-- Running `transducerUnifilarCombDist I O` from state `p` recovers `p` itself. -/
@[simp] theorem transducerUnifilarCombDist_behaviourDist {I O : Dist.{u}}
    (p : OutputFirstCSP Dist.{u} I O) :
    (transducerUnifilarCombDist I O).toComb.behaviourDist p = p := by
  have hrun : ∀ (n : ℕ) (q : OutputFirstCSP Dist.{u} I O) (is : Kleisli.of (tensorPow I n)),
      ((transducerUnifilarCombDist I O).toComb.runDist n).of (is, q) = (q.proc n).of is := by
    intro n; induction n with
    | zero =>
        intro q is; rw [Subsingleton.elim (α := PUnit) is PUnit.unit]
        change ((marginalFst (q.proc 0)).of PUnit.unit).map (·, PUnit.unit) =
          (q.proc 0).of PUnit.unit
        rw [marginalFst_dist_of, StdSimplex.map_map]
        refine Eq.trans (congr_arg (fun f ↦ ((q.proc 0).of PUnit.unit).map f) ?_)
          (StdSimplex.map_id ((q.proc 0).of PUnit.unit))
        exact funext fun z ↦ Prod.ext rfl (Subsingleton.elim _ _)
    | succ n ih =>
        intro q is
        change stdSimplexBind (q.initDist.map (fun o ↦ (o, q.condUpdate is.1 o)))
          (fun oq ↦ (((transducerUnifilarCombDist I O).toComb.runDist n).of (is.2, oq.2)).map
            (oq.1, ·)) = (q.proc (n + 1)).of is
        rw [stdSimplexBind_map]
        have hih : (fun o ↦ (((transducerUnifilarCombDist I O).toComb.runDist n).of
            (is.2, q.condUpdate is.1 o)).map (o, ·)) =
            (fun o ↦ (((q.condUpdate is.1 o).proc n).of is.2).map (o, ·)) :=
          funext fun o ↦ congr_arg (StdSimplex.map (o, ·)) (ih (q.condUpdate is.1 o) is.2)
        rw [hih]
        exact stdSimplexBind_pair_eq_of_condSlice (q.proc (n + 1)) is q.initDist
          (q.marginalFst_proc_of (n + 1) is) (fun o ↦ ((q.condUpdate is.1 o).proc n).of is.2)
          fun o ho ↦ by dsimp only [OutputFirstCSP.condUpdate]; simp only [ho, ↓reduceIte]; rfl
  exact OutputFirstCSP.ext (funext fun n ↦ Dist.hom_ext_apply fun is ↦ hrun n p is)

/-- Canonical behaviour morphism `M ⟶ transducerUnifilarCombDist I O`. -/
def behaviourHomComb {I O : Dist.{u}} (M : UnifilarComb Dist.{u} I O) :
    M ⟶ transducerUnifilarCombDist I O where
  hom := Dist.detMk M.toComb.behaviourDist
  comm := by
    obtain ⟨φ, hφ⟩ := exists_map_eq_of_isDeterministicGiven M.step M.isDeterministicGiven
    rw [← Dist.detMk_id O, ← Dist.detMk_id I, detMk_tensorHom_detMk, detMk_tensorHom_detMk,
      Dist.comp_detMk, Dist.detMk_comp]
    refine Dist.hom_ext_apply fun ip ↦ ?_; let i := ip.1; let s := ip.2
    have hinit : (M.toComb.behaviourDist s).initDist = M.readout.of s := by
      dsimp only [OutputFirstCSP.initDist, CombMachine.behaviourDist, CombMachine.runDist]
      rw [marginalFst_dist_of]; change ((M.readout.of s).map (·, PUnit.unit)).map Prod.fst = _
      rw [StdSimplex.map_map]; exact StdSimplex.map_id _
    have hstep_s : M.step.of (i, s) = (M.readout.of s).map (fun o ↦ (o, φ o (i, s))) :=
      (hφ (i, s)).trans <|
        congr_arg (StdSimplex.map _) (combMachine_marginalFst_step_of M.toComb i s)
    change (M.step.of (i, s)).map (Prod.map id M.toComb.behaviourDist) =
      (M.toComb.behaviourDist s).initDist.map
        (fun o ↦ (o, (M.toComb.behaviourDist s).condUpdate i o))
    rw [hstep_s, StdSimplex.map_map, hinit]
    refine StdSimplex.ext <| Finsupp.mapDomain_congr fun o hx ↦ congr_arg (o, ·) ?_
    have ho : 0 < (M.readout.of s).weights o :=
      lt_of_le_of_ne ((M.readout.of s).weights_nonneg o) (Finsupp.mem_support_iff.mp hx).symm
    refine OutputFirstCSP.ext (funext fun n ↦ Dist.hom_ext_apply fun is ↦ ?_)
    have ho' : 0 < (M.toComb.behaviourDist s).initDist.weights o := by rw [hinit]; exact ho
    dsimp only [OutputFirstCSP.condUpdate]; simp only [ho', ↓reduceIte]
    have hproc : (M.toComb.behaviourDist s).proc (n + 1) =
        Dist.homMk (A := tensorPow I (n + 1)) (fun js ↦ stdSimplexBind (M.readout.of s)
          (fun o' ↦ ((M.toComb.runDist n).of (js.2, φ o' (js.1, s))).map (o', ·))) := by
      refine Dist.hom_ext_apply fun js ↦ ?_
      change stdSimplexBind (M.step.of (js.1, s))
        (fun os' ↦ ((M.toComb.runDist n).of (js.2, os'.2)).map (os'.1, ·)) = _
      rw [hφ (js.1, s), combMachine_marginalFst_step_of M.toComb js.1 s, stdSimplexBind_map]; rfl
    rw [hproc]
    exact (distCondSlice_bind_pair (A := tensorPow I (n + 1)) (fun _ ↦ M.readout.of s)
      (fun js o' ↦ (M.toComb.runDist n).of (js.2, φ o' (js.1, s))) (i, is) ho).symm

/-- When `[Nonempty (Kleisli.of I)]`, `transducerUnifilarCombDist I O` is terminal in
`UnifilarComb Dist.{u} I O`. -/
def isTerminalTransducerCombDist (I O : Dist.{u}) [Nonempty (Kleisli.of I)] :
    Limits.IsTerminal (transducerUnifilarCombDist I O) :=
  Limits.IsTerminal.ofUniqueHom behaviourHomComb fun M f ↦ by
    ext : 1
    have hread := f.readout_eq_of_point (Dist.detMk (fun _ ↦ Classical.arbitrary (Kleisli.of I)))
    obtain ⟨φ, hφ⟩ := Classical.axiomOfChoice ((deterministic_dist_iff f.hom).mp inferInstance)
    refine Dist.hom_ext_apply fun s ↦ ?_
    rw [hφ s, ← transducerUnifilarCombDist_behaviourDist (φ s)]
    refine congr_arg (StdSimplex.single (R := ℝ)) (OutputFirstCSP.ext <| funext fun n ↦ ?_)
    refine Dist.hom_ext_apply fun is ↦ ?_
    have hrun := CombMachine.Hom.runDist_eq (M := M.toComb)
      (N := (transducerUnifilarCombDist I O).toComb) ⟨f.hom, f.comm⟩ hread n is s
    dsimp only at hrun; rw [hφ s, stdSimplexBind_single] at hrun; exact hrun.symm
/-! ### 4. Empty-input sharpness counterexample and one-state repair -/

/-- Constant output-first CSP on empty input `Dist.of Empty` emitting `b : Bool` at step `0`. -/
def constOutputFirstCSP (b : Bool) : OutputFirstCSP Dist.{0} (Dist.of Empty) (Dist.of Bool) where
  proc | 0 => Dist.detMk (fun _ ↦ (b, PUnit.unit)) | _ + 1 => Dist.homMk (fun p ↦ p.1.elim)
  causal _ := Dist.hom_ext_apply fun p ↦ p.1.elim
/-- `OutputFirstCSP Dist.{0} (Dist.of Empty) (Dist.of Bool)` has at least two distinct elements. -/
theorem nontrivial_outputFirstCSP_empty_bool :
    Nontrivial (OutputFirstCSP Dist.{0} (Dist.of Empty) (Dist.of Bool)) :=
  ⟨constOutputFirstCSP true, constOutputFirstCSP false, fun h ↦ by
    have hp := congr_arg (fun q ↦ Dist.prob (q.proc 0) PUnit.unit (true, PUnit.unit)) h
    simp [constOutputFirstCSP] at hp⟩
/-- One-state unifilar comb machine on `Dist.of PUnit` when `I` is empty and `O` is nonempty. -/
@[implicit_reducible] def unitTerminalUnifilarCombDist (I O : Dist.{u}) [IsEmpty (Kleisli.of I)]
    [Nonempty (Kleisli.of O)] : UnifilarComb Dist.{u} I O where
  toComb := { state := Dist.of PUnit, step := Dist.homMk (fun p ↦ isEmptyElim p.1)
              readout := Dist.detMk (fun _ ↦ Classical.arbitrary (Kleisli.of O))
              marginalFst_step := Dist.hom_ext_apply fun p ↦ isEmptyElim p.1 }
  isDeterministicGiven := by
    have hc : IsConditional (Dist.homMk (fun p : Kleisli.of (I ⊗ Dist.of PUnit) ↦ isEmptyElim p.1))
        (Dist.detMk (fun _ : Kleisli.of (O ⊗ (I ⊗ Dist.of PUnit)) ↦ PUnit.unit)) :=
      (isConditional_dist_iff _ _).mpr fun p _ _ ↦ isEmptyElim p.1
    exact hc.isDeterministicGiven_of_deterministic
/-- When `I = Dist.of Empty` and `O = Dist.of Bool`, `transducerUnifilarCombDist I O` is not
terminal in `UnifilarComb Dist.{0} I O`. -/
theorem isEmpty_isTerminal_transducerComb_empty_bool :
    IsEmpty (Limits.IsTerminal (transducerUnifilarCombDist (Dist.of Empty) (Dist.of Bool))) :=
  ⟨fun hterm ↦ by
    let M₀ := unitTerminalUnifilarCombDist (Dist.of Empty) (Dist.of Bool)
    let T₀ := transducerUnifilarCombDist (Dist.of Empty) (Dist.of Bool)
    let mkHom (b : Bool) : M₀ ⟶ T₀ := { hom := Dist.detMk (fun _ ↦ constOutputFirstCSP b)
                                        comm := Dist.hom_ext_apply fun p ↦ p.1.elim }
    have hprob := congr_arg (fun f : M₀ ⟶ T₀ ↦ f.hom.of PUnit.unit)
      (hterm.hom_ext (mkHom true) (mkHom false))
    have hp := congr_arg (fun q ↦ Dist.prob (q.proc 0) PUnit.unit (true, PUnit.unit))
      (StdSimplex.single_injective hprob)
    simp [constOutputFirstCSP] at hp⟩
/-- When `IsEmpty (Kleisli.of I)` and `Nonempty (Kleisli.of O)`, the one-state machine
`unitTerminalUnifilarCombDist I O` on `Dist.of PUnit` is terminal in `UnifilarComb Dist.{u} I O`. -/
def isTerminalUnitUnifilarCombDist (I O : Dist.{u}) [IsEmpty (Kleisli.of I)]
    [Nonempty (Kleisli.of O)] : Limits.IsTerminal (unitTerminalUnifilarCombDist I O) :=
  Limits.IsTerminal.ofUniqueHom
    (fun _ ↦ { hom := Dist.detMk (fun _ ↦ PUnit.unit)
               comm := Dist.hom_ext_apply fun p ↦ isEmptyElim p.1 })
    (fun M f ↦ by
      exact UnifilarComb.Hom.ext ((eq_discard_of_unit f.hom).trans (discard_dist_eq M.state)))

/-! ### 5. Unconditional terminal unifilar Mealy transducer in `Dist` -/

/-- Time-`1` output distribution `p_2(o | i)` of an input-first CSP in `Dist.{u}`. -/
def InputFirstCSP.firstOut {I O : Dist.{u}} (p : InputFirstCSP Dist.{u} I O) (i : Kleisli.of I) :
    StdSimplex ℝ (Kleisli.of O) := (marginalFst (p.proc 1)).of (i, PUnit.unit)
/-- Stage `p.proc (n + 1)` of an input-first CSP in `Dist.{u}` has first marginal `p.firstOut i`. -/
theorem InputFirstCSP.marginalFst_proc_succ_of {I O : Dist.{u}} (p : InputFirstCSP Dist.{u} I O)
    (n : ℕ) (i : Kleisli.of I) (is : Kleisli.of (tensorPow I n)) :
    (marginalFst (p.proc (n + 1))).of (i, is) = p.firstOut i := by
  rw [p.marginalFst_proc_succ n, ← Dist.detMk_id I, discard_dist_eq, detMk_tensorHom_detMk,
    Dist.detMk_comp]; rfl

/-- Bayesian conditional update of an input-first CSP in `Dist.{u}` given `(i, o)`. -/
def InputFirstCSP.condUpdate {I O : Dist.{u}} (p : InputFirstCSP Dist.{u} I O)
    (i : Kleisli.of I) (o : Kleisli.of O) : InputFirstCSP Dist.{u} I O where
  proc n := if 0 < (p.firstOut i).weights o then
    Dist.homMk (fun is ↦ distCondSlice (p.proc (n + 1)) (i, is) o) else p.proc n
  causal n := by
    by_cases hm : 0 < (p.firstOut i).weights o <;> simp only [hm, ↓reduceIte]
    · refine causal_of_dropLast _ _ fun is ↦ ?_
      have hm' : 0 < ((marginalFst (p.proc (n + 2))).of (i, is)).weights o := by
        rw [p.marginalFst_proc_succ_of (n + 1) i is]; exact hm
      change (distCondSlice (p.proc (n + 2)) (i, is) o).map (dropLastFn O n) = _
      rw [distCondSlice_comp_detMk (p.proc (n + 2)) (dropLastFn O n) hm',
        ← discardLast_dist_eq O n, ← discardLast_succ, p.causal (n + 1),
        discardLast_dist_eq I (n + 1), Dist.detMk_comp]
      have hm₁ : 0 < Dist.prob (marginalFst (p.proc (n + 1))) (i, dropLastFn I n is) o := by
        change 0 < ((marginalFst (p.proc (n + 1))).of (i, dropLastFn I n is)).weights o
        rw [p.marginalFst_proc_succ_of n i]; exact hm
      exact distCondSlice_eq_of_of_eq _ (p.proc (n + 1)) rfl hm₁
    · exact p.causal n
/-- Explicit transition-probability formula for `InputFirstCSP.condUpdate` when `p_2(o | i) > 0`. -/
theorem InputFirstCSP.prob_condUpdate_of_pos {I O : Dist.{u}} (p : InputFirstCSP Dist.{u} I O)
    {i : Kleisli.of I} {o : Kleisli.of O} (hm : 0 < (p.firstOut i).weights o) (n : ℕ)
    (is : Kleisli.of (tensorPow I n)) (os : Kleisli.of (tensorPow O n)) :
    Dist.prob ((p.condUpdate i o).proc n) is os =
      Dist.prob (p.proc (n + 1)) (i, is) (o, os) / (p.firstOut i).weights o := by
  have hm_eq : Dist.prob (marginalFst (p.proc (n + 1))) (i, is) o = (p.firstOut i).weights o :=
    congr_arg (StdSimplex.weights · o) (p.marginalFst_proc_succ_of n i is)
  dsimp only [InputFirstCSP.condUpdate]; simp only [hm, ↓reduceIte, Dist.prob_homMk]
  rw [weights_distCondSlice_of_pos (p.proc (n + 1)) (hm_eq.symm ▸ hm) os, hm_eq]

/-- Transducer unifilar Mealy machine on `Dist.of (InputFirstCSP Dist.{u} I O)`. -/
@[implicit_reducible]
def transducerUnifilarMealyDist (I O : Dist.{u}) : UnifilarMealy Dist.{u} I O where
  toMealy := { state := Dist.of (InputFirstCSP Dist.{u} I O)
               step := Dist.homMk (fun ip ↦
                 (ip.2.firstOut ip.1).map (fun o ↦ (o, ip.2.condUpdate ip.1 o))) }
  isDeterministicGiven := by
    exact isDeterministicGiven_map_pair (A := I ⊗ Dist.of (InputFirstCSP Dist.{u} I O))
      (fun ip ↦ ip.2.firstOut ip.1) (fun ip o ↦ ip.2.condUpdate ip.1 o)

/-- `n`-step execution of a Mealy machine `M` in `Dist.{u}`. -/
def MealyMachine.runDist {I O : Dist.{u}} (M : MealyMachine Dist.{u} I O) :
    (n : ℕ) → tensorPow I n ⊗ M.state ⟶ tensorPow O n
  | 0 => Dist.detMk (fun _ ↦ PUnit.unit)
  | n + 1 => Dist.homMk (fun ps ↦ stdSimplexBind (M.step.of (ps.1.1, ps.2))
      (fun os' ↦ ((M.runDist n).of (ps.1.2, os'.2)).map (os'.1, ·)))
private theorem mealyMachine_runDist_causal {I O : Dist.{u}} (M : MealyMachine Dist.{u} I O) :
    ∀ (n : ℕ) (is : Kleisli.of (tensorPow I (n + 1))) (s : Kleisli.of M.state),
      ((M.runDist (n + 1)).of (is, s)).map (dropLastFn O n) =
        (M.runDist n).of (dropLastFn I n is, s)
  | 0, _, _ => Subsingleton.elim (α := StdSimplex ℝ PUnit) _ _
  | n + 1, is, s => by
      dsimp only [MealyMachine.runDist, dropLastFn]
      change (stdSimplexBind (M.step.of (is.1, s))
        (fun os' ↦ ((M.runDist (n + 1)).of (is.2, os'.2)).map (os'.1, ·))).map
          (Prod.map id (dropLastFn O n)) = stdSimplexBind (M.step.of (is.1, s))
            (fun os' ↦ ((M.runDist n).of (dropLastFn I n is.2, os'.2)).map (os'.1, ·))
      rw [map_stdSimplexBind]
      refine congr_arg (stdSimplexBind (M.step.of (is.1, s))) (funext fun os' ↦ ?_)
      rw [StdSimplex.map_map, ← mealyMachine_runDist_causal M n is.2 os'.2, StdSimplex.map_map]; rfl
/-- Input-first CSP generated by state `s` of a Mealy machine `M` in `Dist.{u}`. -/
def MealyMachine.behaviourDist {I O : Dist.{u}} (M : MealyMachine Dist.{u} I O)
    (s : Kleisli.of M.state) : InputFirstCSP Dist.{u} I O where
  proc n := Dist.homMk (fun is ↦ (M.runDist n).of (is, s))
  causal n := by exact causal_of_dropLast _ _ fun is ↦ mealyMachine_runDist_causal M n is s

/-- Unconditional intertwining of `MealyMachine.runDist` along any Mealy machine morphism. -/
theorem MealyMachine.Hom.runDist_eq {I O : Dist.{u}} {M N : MealyMachine Dist.{u} I O} (f : M ⟶ N) :
    ∀ (n : ℕ) (is : Kleisli.of (tensorPow I n)) (s : Kleisli.of M.state),
      (M.runDist n).of (is, s) = stdSimplexBind (f.hom.of s) (fun t ↦ (N.runDist n).of (is, t))
  | 0, _, _ => Subsingleton.elim (α := StdSimplex ℝ PUnit) _ _
  | n + 1, is, s => by
      have hcomm := congr_arg (fun m : I ⊗ M.state ⟶ O ⊗ N.state ↦ m.of (is.1, s)) f.comm
      rw [id_tensorHom, id_tensorHom, Dist.comp_of_apply, Dist.comp_of_apply] at hcomm
      change stdSimplexBind (M.step.of (is.1, s)) (fun os' ↦ (f.hom.of os'.2).map (os'.1, ·)) =
        stdSimplexBind ((f.hom.of s).map (is.1, ·)) (fun it ↦ N.step.of it) at hcomm
      rw [stdSimplexBind_map] at hcomm
      change stdSimplexBind (M.step.of (is.1, s))
        (fun os' ↦ ((M.runDist n).of (is.2, os'.2)).map (os'.1, ·)) =
        stdSimplexBind (f.hom.of s) (fun t ↦ stdSimplexBind (N.step.of (is.1, t))
          (fun ot' ↦ ((N.runDist n).of (is.2, ot'.2)).map (ot'.1, ·)))
      have hstep : (fun os' : Kleisli.of (O ⊗ M.state) ↦
          ((M.runDist n).of (is.2, os'.2)).map (os'.1, ·)) =
          (fun os' ↦ stdSimplexBind ((f.hom.of os'.2).map (os'.1, ·))
            (fun ot' ↦ ((N.runDist n).of (is.2, ot'.2)).map (ot'.1, ·))) := by
        ext os' y; rw [f.runDist_eq n is.2 os'.2, map_stdSimplexBind, stdSimplexBind_map]
      rw [hstep, ← stdSimplexBind_assoc, hcomm, stdSimplexBind_assoc]; rfl

/-- Running `transducerUnifilarMealyDist I O` from state `p` recovers `p`. -/
@[simp] theorem transducerUnifilarMealyDist_behaviourDist {I O : Dist.{u}}
    (p : InputFirstCSP Dist.{u} I O) :
    (transducerUnifilarMealyDist I O).toMealy.behaviourDist p = p := by
  have hrun : ∀ (n : ℕ) (q : InputFirstCSP Dist.{u} I O) (is : Kleisli.of (tensorPow I n)),
      ((transducerUnifilarMealyDist I O).toMealy.runDist n).of (is, q) = (q.proc n).of is := by
    intro n; induction n with
    | zero => intro _ _; exact Subsingleton.elim (α := StdSimplex ℝ PUnit) _ _
    | succ n ih =>
        intro q is
        change stdSimplexBind ((q.firstOut is.1).map (fun o ↦ (o, q.condUpdate is.1 o)))
          (fun oq ↦ (((transducerUnifilarMealyDist I O).toMealy.runDist n).of (is.2, oq.2)).map
            (oq.1, ·)) = (q.proc (n + 1)).of is
        rw [stdSimplexBind_map]
        have hih : (fun o ↦ (((transducerUnifilarMealyDist I O).toMealy.runDist n).of
            (is.2, q.condUpdate is.1 o)).map (o, ·)) =
            (fun o ↦ (((q.condUpdate is.1 o).proc n).of is.2).map (o, ·)) :=
          funext fun o ↦ congr_arg (StdSimplex.map (o, ·)) (ih (q.condUpdate is.1 o) is.2)
        rw [hih]
        exact stdSimplexBind_pair_eq_of_condSlice (q.proc (n + 1)) is (q.firstOut is.1)
          (q.marginalFst_proc_succ_of n is.1 is.2) (fun o ↦ ((q.condUpdate is.1 o).proc n).of is.2)
          fun o ho ↦ by dsimp only [InputFirstCSP.condUpdate]; simp only [ho, ↓reduceIte]; rfl
  exact InputFirstCSP.ext (funext fun n ↦ Dist.hom_ext_apply fun is ↦ hrun n p is)

/-- Canonical behaviour morphism `M ⟶ transducerUnifilarMealyDist I O`. -/
def behaviourHomMealy {I O : Dist.{u}} (M : UnifilarMealy Dist.{u} I O) :
    M ⟶ transducerUnifilarMealyDist I O where
  hom := Dist.detMk M.toMealy.behaviourDist
  comm := by
    obtain ⟨φ, hφ⟩ := exists_map_eq_of_isDeterministicGiven M.step M.isDeterministicGiven
    rw [← Dist.detMk_id O, ← Dist.detMk_id I, detMk_tensorHom_detMk, detMk_tensorHom_detMk,
      Dist.comp_detMk, Dist.detMk_comp]
    refine Dist.hom_ext_apply fun ip ↦ ?_; let i := ip.1; let s := ip.2
    have hfirst : (M.toMealy.behaviourDist s).firstOut i = (marginalFst M.step).of (i, s) := by
      rw [InputFirstCSP.firstOut, marginalFst_dist_of, marginalFst_dist_of]
      change (stdSimplexBind (M.step.of (i, s))
        (fun os' ↦ ((M.toMealy.runDist 0).of (PUnit.unit, os'.2)).map (os'.1, ·))).map Prod.fst = _
      rw [map_stdSimplexBind]
      have hc : (fun os' : Kleisli.of (O ⊗ M.state) ↦
          (((M.toMealy.runDist 0).of (PUnit.unit, os'.2)).map (os'.1, ·)).map Prod.fst) =
          (fun os' ↦ StdSimplex.single os'.1) := funext fun os' ↦ by
        rw [StdSimplex.map_map]; exact StdSimplex.map_const _ os'.1
      rw [hc, stdSimplexBind_comp_single]
    change (M.step.of (i, s)).map (Prod.map id M.toMealy.behaviourDist) =
      ((M.toMealy.behaviourDist s).firstOut i).map
        (fun o ↦ (o, (M.toMealy.behaviourDist s).condUpdate i o))
    rw [hφ (i, s), StdSimplex.map_map, hfirst]
    refine StdSimplex.ext <| Finsupp.mapDomain_congr fun o hx ↦ congr_arg (o, ·) ?_
    have ho : 0 < ((marginalFst M.step).of (i, s)).weights o :=
      lt_of_le_of_ne (((marginalFst M.step).of (i, s)).weights_nonneg o)
        (Finsupp.mem_support_iff.mp hx).symm
    refine InputFirstCSP.ext (funext fun n ↦ Dist.hom_ext_apply fun is ↦ ?_)
    have ho' : 0 < ((M.toMealy.behaviourDist s).firstOut i).weights o := by rw [hfirst]; exact ho
    dsimp only [InputFirstCSP.condUpdate]; simp only [ho', ↓reduceIte]
    have hproc : (M.toMealy.behaviourDist s).proc (n + 1) =
        Dist.homMk (A := tensorPow I (n + 1)) (fun js ↦
          stdSimplexBind ((marginalFst M.step).of (js.1, s))
            (fun o' ↦ ((M.toMealy.runDist n).of (js.2, φ o' (js.1, s))).map (o', ·))) := by
      refine Dist.hom_ext_apply fun js ↦ ?_
      change stdSimplexBind (M.step.of (js.1, s))
        (fun os' ↦ ((M.toMealy.runDist n).of (js.2, os'.2)).map (os'.1, ·)) = _
      rw [hφ (js.1, s), stdSimplexBind_map]; rfl
    rw [hproc]
    exact (distCondSlice_bind_pair (A := tensorPow I (n + 1))
      (fun js ↦ (marginalFst M.step).of (js.1, s))
      (fun js o' ↦ (M.toMealy.runDist n).of (js.2, φ o' (js.1, s))) (i, is) ho).symm

/-- For every `I, O : Dist.{u}`, `transducerUnifilarMealyDist I O` is terminal in
`UnifilarMealy Dist.{u} I O`. -/
def isTerminalTransducerMealyDist (I O : Dist.{u}) :
    Limits.IsTerminal (transducerUnifilarMealyDist I O) :=
  Limits.IsTerminal.ofUniqueHom behaviourHomMealy fun M f ↦ by
    ext : 1
    obtain ⟨φ, hφ⟩ := Classical.axiomOfChoice ((deterministic_dist_iff f.hom).mp inferInstance)
    refine Dist.hom_ext_apply fun s ↦ ?_
    rw [hφ s, ← transducerUnifilarMealyDist_behaviourDist (φ s)]
    refine congr_arg (StdSimplex.single (R := ℝ)) (InputFirstCSP.ext <| funext fun n ↦ ?_)
    refine Dist.hom_ext_apply fun is ↦ ?_
    have hrun := MealyMachine.Hom.runDist_eq (M := M.toMealy)
      (N := (transducerUnifilarMealyDist I O).toMealy) ⟨f.hom, f.comm⟩ n is s
    dsimp only at hrun; rw [hφ s, stdSimplexBind_single] at hrun; exact hrun.symm

/-! ### 6. Convex mixtures of transducers and Bayesian filtering -/

/-- Convex mixture of a distribution over output-first CSPs via `Convexity.iConvexComb`. -/
def OutputFirstCSP.mixture {I O : Dist.{u}}
    (μ : StdSimplex ℝ (OutputFirstCSP Dist.{u} I O)) : OutputFirstCSP Dist.{u} I O where
  proc n := Dist.homMk (fun is ↦ μ.iConvexComb (fun p ↦ (p.proc n).of is))
  causal n := by
    refine causal_of_dropLast _ _ fun is ↦ ?_
    change (stdSimplexBind μ (fun p ↦ (p.proc (n + 1)).of is)).map (dropLastFn O (n + 1)) =
      stdSimplexBind μ (fun p ↦ (p.proc n).of (dropLastFn I n is))
    rw [map_stdSimplexBind]; refine congr_arg (stdSimplexBind μ) (funext fun p ↦ ?_)
    have hc := p.causal n
    rw [discardLast_dist_eq O (n + 1), discardLast_dist_eq I n, Dist.comp_detMk, Dist.detMk_comp]
      at hc
    exact congr_arg (fun m : tensorPow I (n + 1) ⟶ tensorPow O (n + 1) ↦ m.of is) hc

/-- `OutputFirstCSP Dist.{u} I O` is a real convex space under `OutputFirstCSP.mixture`. -/
instance instConvexSpaceOutputFirstCSPDist (I O : Dist.{u}) :
    ConvexSpace ℝ (OutputFirstCSP Dist.{u} I O) where
  sConvexComb := OutputFirstCSP.mixture
  sConvexComb_single p := OutputFirstCSP.ext (funext fun n ↦
    Dist.hom_ext_apply fun is ↦ stdSimplexBind_single p (fun q ↦ (q.proc n).of is))
  assoc σ := OutputFirstCSP.ext (funext fun n ↦ Dist.hom_ext_apply fun is ↦ by
    have hid : σ.join = stdSimplexBind σ id := by change σ.join = (σ.map id).join; simp
    change stdSimplexBind (σ.map OutputFirstCSP.mixture) (fun p ↦ (p.proc n).of is) =
      stdSimplexBind σ.join (fun p ↦ (p.proc n).of is)
    rw [hid, stdSimplexBind_map, stdSimplexBind_assoc]; rfl)

/-- Bayesian filter unifilar comb machine on `distObj (transducerUnifilarCombDist I O).state`,
matching `bayesianFilterComb.obj (forgetUnifilarComb.obj (transducerUnifilarCombDist I O))`
(`B(F(T, ω))` of `act2023.tex:2367–2371`, defined directly to keep `DistTransducers` independent of
`FilteringAdjunction`). -/
@[implicit_reducible] def bayesianFilterTransducerCombDist (I O : Dist.{u}) :
    UnifilarComb Dist.{u} I O where
  toComb := { state := distObj (transducerUnifilarCombDist I O).state
              step := condDist ((𝟙 I ⊗ₘ samp (transducerUnifilarCombDist I O).state) ≫
                (transducerUnifilarCombDist I O).step)
              readout := samp (transducerUnifilarCombDist I O).state ≫
                (transducerUnifilarCombDist I O).readout
              marginalFst_step := by
                rw [marginalFst_condDist, marginalFst_comp,
                  (transducerUnifilarCombDist I O).toComb.marginalFst_step, ← Category.assoc,
                  tensorHom_comp_tensorHom, discard_natural] }
  isDeterministicGiven := isDeterministicGiven_condDist _

/-- Component equations verifying `bayesianFilterTransducerCombDist I O` matches
`B(F(T, ω))` on state, step, and readout (`act2023.tex:2367–2371`). -/
theorem bayesianFilterTransducerCombDist_components (I O : Dist.{u}) :
    (bayesianFilterTransducerCombDist I O).state = distObj (transducerUnifilarCombDist I O).state ∧
      (bayesianFilterTransducerCombDist I O).step =
        condDist ((𝟙 I ⊗ₘ samp (transducerUnifilarCombDist I O).state) ≫
          (transducerUnifilarCombDist I O).step) ∧
      (bayesianFilterTransducerCombDist I O).readout =
        samp (transducerUnifilarCombDist I O).state ≫
          (transducerUnifilarCombDist I O).readout :=
  ⟨rfl, rfl, rfl⟩

/-- Belief `μ` has behaviour `OutputFirstCSP.mixture μ` in `bayesianFilterTransducerCombDist`. -/
@[simp] theorem bayesianFilterTransducerCombDist_behaviourDist {I O : Dist.{u}}
    (μ : StdSimplex ℝ (OutputFirstCSP Dist.{u} I O)) :
    (bayesianFilterTransducerCombDist I O).toComb.behaviourDist μ = OutputFirstCSP.mixture μ := by
  let sampHom : (bayesianFilterTransducerCombDist I O).toComb ⟶
      (transducerUnifilarCombDist I O).toComb :=
    { hom := samp (transducerUnifilarCombDist I O).state, comm := condDist_comp_samp _ }
  refine OutputFirstCSP.ext (funext fun n ↦ Dist.hom_ext_apply fun is ↦ ?_)
  have hrun := CombMachine.Hom.runDist_eq sampHom rfl n is μ
  change ((bayesianFilterTransducerCombDist I O).toComb.runDist n).of (is, μ) =
    stdSimplexBind μ (fun p ↦ (p.proc n).of is)
  rw [hrun]; refine congr_arg (stdSimplexBind μ) (funext fun p ↦ ?_)
  exact congr_arg (fun m : tensorPow I n ⟶ tensorPow O (n + 1) ↦ m.of is)
    (congr_arg (fun q ↦ q.proc n) (transducerUnifilarCombDist_behaviourDist p))

/-- Point-mass lift of `OutputFirstCSP.mixture` into `transducerUnifilarCombDist I O`. -/
def mixtureHomComb (I O : Dist.{u}) :
    bayesianFilterTransducerCombDist I O ⟶ transducerUnifilarCombDist I O where
  hom := Dist.detMk OutputFirstCSP.mixture
  comm := by
    have hEq : Dist.detMk (A := (bayesianFilterTransducerCombDist I O).state)
        (B := (transducerUnifilarCombDist I O).state) OutputFirstCSP.mixture =
        (behaviourHomComb (bayesianFilterTransducerCombDist I O)).hom :=
      Dist.hom_ext_apply fun μ ↦ congr_arg (StdSimplex.single (R := ℝ))
        (bayesianFilterTransducerCombDist_behaviourDist μ).symm
    rw [hEq]; exact (behaviourHomComb (bayesianFilterTransducerCombDist I O)).comm

/-- Readout compatibility of `OutputFirstCSP.mixture` with `bayesianFilterTransducerCombDist`. -/
theorem mixtureHomComb_readout (I O : Dist.{u}) :
    (bayesianFilterTransducerCombDist I O).readout =
      (mixtureHomComb I O).hom ≫ (transducerUnifilarCombDist I O).readout := by
  dsimp only [bayesianFilterTransducerCombDist, mixtureHomComb]
  change samp (transducerUnifilarCombDist I O).state ≫ (transducerUnifilarCombDist I O).readout =
    Dist.detMk OutputFirstCSP.mixture ≫ (transducerUnifilarCombDist I O).readout
  rw [Dist.detMk_comp]; refine Dist.hom_ext_apply fun μ ↦ ?_
  have hinit : OutputFirstCSP.initDist (I := I) (O := O) =
      fun p ↦ ((p.proc 0).of PUnit.unit).map Prod.fst :=
    funext fun p ↦ marginalFst_dist_of (p.proc 0) PUnit.unit
  rw [Dist.comp_of_apply]
  change stdSimplexBind μ OutputFirstCSP.initDist = (OutputFirstCSP.mixture μ).initDist
  rw [OutputFirstCSP.initDist, marginalFst_dist_of, hinit]
  exact (map_stdSimplexBind μ (fun p ↦ (p.proc 0).of PUnit.unit) Prod.fst).symm

/-- When `[Nonempty (Kleisli.of I)]`, the unique terminal morphism from
`bayesianFilterTransducerCombDist I O` acts by `StdSimplex.single ∘ OutputFirstCSP.mixture`. -/
theorem terminalFrom_bayesianFilterTransducerCombDist (I O : Dist.{u}) [Nonempty (Kleisli.of I)] :
    (isTerminalTransducerCombDist I O).from (bayesianFilterTransducerCombDist I O) =
      mixtureHomComb I O ∧
    ∀ μ : StdSimplex ℝ (OutputFirstCSP Dist.{u} I O),
      ((isTerminalTransducerCombDist I O).from (bayesianFilterTransducerCombDist I O)).hom.of μ =
        StdSimplex.single (R := ℝ) (OutputFirstCSP.mixture μ) := by
  have hEq := (isTerminalTransducerCombDist I O).hom_ext
    ((isTerminalTransducerCombDist I O).from (bayesianFilterTransducerCombDist I O))
    (mixtureHomComb I O)
  exact ⟨hEq, fun μ ↦ by rw [hEq]; rfl⟩

end Papers.arxiv_2305_02826
