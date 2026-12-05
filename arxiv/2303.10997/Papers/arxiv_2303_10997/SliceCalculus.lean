/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rich\'ard Gr\"unwald and Zsolt P\'ales, "On
   the invariance of the arithmetic mean with respect to generalized Bajraktarevi\'c means",
   arXiv:2303.10997 (v1), https://arxiv.org/abs/2303.10997v1 (DOI:
   https://doi.org/10.1007/s10474-022-01230-5). Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PlanarPartial
public import Papers.arxiv_2303_10997.MeansRegularity

import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Slice Partial Derivative Predicates and Open-Set Calculus Helpers

Formalization of coordinate-slice partial differentiability predicates (`HasPartialFstAt`,
`HasPartialSndAt`), iterated mixed slice differentiability orders (`HasPartialOrdOn`),
diagonal/open-set congruence and additivity lemmas for mixed partial derivatives `_root_.partialFst`
and `_root_.partialSnd`, and coordinate-sum partial derivative identities used across
`arXiv:2303.10997v1`.

## Main declarations

- **Slice differentiability predicates**:
  `HasPartialFstAt`, `hasPartialFstAt_def`, `hasPartialFstAt_iff`,
  `HasPartialFstAt.hasDerivAt`, `HasPartialFstAt.congr_of_eventuallyEq`,
  `HasPartialFstAt.congrOn`, `HasPartialSndAt`, `hasPartialSndAt_def`,
  `hasPartialSndAt_iff`, `HasPartialSndAt.hasDerivAt`,
  `HasPartialSndAt.congr_of_eventuallyEq`, `HasPartialSndAt.congrOn`.
- **Iterated slice derivatives and mixed order predicates**:
  `partialFst_iterate_eq_iteratedDeriv`, `partialSnd_iterate_eq_iteratedDeriv`,
  `eq_zero_of_hasDerivAt_eq_zero_on`, `hasDerivAt_slice_fst`, `hasDerivAt_slice_snd`,
  `hasDerivAt_partialFst_slice`, `hasDerivAt_partialSnd_slice`, `hasDerivAt_deriv_on`,
  `HasPartialOrdOn`, `hasPartialOrdOn_def`, `hasPartialOrdOn_iff`, `HasPartialOrdOn.mono`,
  `HasPartialOrdOn.of_le_fst`, `HasPartialOrdOn.congrOn`,
  `hasPartialFstAt_of_hasPartialOrdOn`, `hasPartialSndAt_of_hasPartialOrdOn`,
  `IsSeparatelyDiffOrderOn.hasPartialOrdOn_zero`.
- **Open-set congruence, additivity, and coordinate-sum partial derivatives**:
  `partialFst_iterate_partialSnd_iterate_congrOn`,
  `partialFst_iterate_partialSnd_iterate_add_on`, `partialFst_add_on`, `partialSnd_add_on`,
  `partialFst_partialSnd_add_on`, `partialFst_two_partialSnd_add_on`,
  `partialFst_two_partialSnd_two_add_on`, `partialFst_add_fst_snd`, `partialSnd_add_fst_snd`,
  `partialFst_partialSnd_add_fst_snd`, `partialFst_two_partialSnd_add_fst_snd`,
  `partialFst_two_partialSnd_two_add_fst_snd`.

## Source correspondence

- `main.tex` (`arXiv:2303.10997v1`):
  - Sections 5–6: slice differentiability and open-set partial-derivative additivity helpers
    supporting the diagonal derivative formulas and invariance equation reductions.

## Formalization notes

None.
-/

namespace Papers.arxiv_2303_10997

open Filter Set Topology

public section

/-! ### 1. First-Order Slice Differentiability Predicates -/

/-- Existence of the horizontal partial derivative of `F : ℝ × ℝ → ℝ` at `z`. -/
def HasPartialFstAt (F : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : Prop :=
  DifferentiableAt ℝ (fun x ↦ F (x, z.2)) z.1

/-- Definitional equality for `HasPartialFstAt`. -/
theorem hasPartialFstAt_def (F : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    HasPartialFstAt F z = DifferentiableAt ℝ (fun x ↦ F (x, z.2)) z.1 := by
  rfl

/-- Characterization of `HasPartialFstAt`. -/
@[simp, grind =]
theorem hasPartialFstAt_iff (F : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    HasPartialFstAt F z ↔ DifferentiableAt ℝ (fun x ↦ F (x, z.2)) z.1 := by
  rfl

/-- Existence of the vertical partial derivative of `F : ℝ × ℝ → ℝ` at `z`. -/
def HasPartialSndAt (F : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : Prop :=
  DifferentiableAt ℝ (fun y ↦ F (z.1, y)) z.2

/-- Definitional equality for `HasPartialSndAt`. -/
theorem hasPartialSndAt_def (F : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    HasPartialSndAt F z = DifferentiableAt ℝ (fun y ↦ F (z.1, y)) z.2 := by
  rfl

/-- Characterization of `HasPartialSndAt`. -/
@[simp, grind =]
theorem hasPartialSndAt_iff (F : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    HasPartialSndAt F z ↔ DifferentiableAt ℝ (fun y ↦ F (z.1, y)) z.2 := by
  rfl

namespace HasPartialFstAt

/-- A horizontally differentiable slice has derivative `_root_.partialFst F z`. -/
theorem hasDerivAt {F : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (hF : HasPartialFstAt F z) :
    HasDerivAt (fun x ↦ F (x, z.2)) (_root_.partialFst F z) z.1 := by
  rw [_root_.partialFst_def]
  exact DifferentiableAt.hasDerivAt ((hasPartialFstAt_iff F z).mp hF)

/-- Transport `HasPartialFstAt` along eventual horizontal equality at `z.1`. -/
theorem congr_of_eventuallyEq {F G : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (hF : HasPartialFstAt F z)
    (h : (fun x ↦ F (x, z.2)) =ᶠ[𝓝 z.1] fun x ↦ G (x, z.2)) :
    HasPartialFstAt G z :=
  (hasPartialFstAt_iff G z).mpr
    (DifferentiableAt.congr_of_eventuallyEq ((hasPartialFstAt_iff F z).mp hF) h.symm)

/-- Transport `HasPartialFstAt` along agreement on an open set containing `z`. -/
theorem congrOn {F G : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} {z : ℝ × ℝ} (hF : HasPartialFstAt F z)
    (hU : IsOpen U) (hz : z ∈ U) (heq : EqOn F G U) : HasPartialFstAt G z := by
  refine hF.congr_of_eventuallyEq ?_
  have hmem : {x : ℝ | (x, z.2) ∈ U} ∈ 𝓝 z.1 :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hU.mem_nhds hz)
  filter_upwards [hmem] with x hx
  exact heq hx

end HasPartialFstAt

namespace HasPartialSndAt

/-- A vertically differentiable slice has derivative `_root_.partialSnd F z`. -/
theorem hasDerivAt {F : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (hF : HasPartialSndAt F z) :
    HasDerivAt (fun y ↦ F (z.1, y)) (_root_.partialSnd F z) z.2 := by
  rw [_root_.partialSnd_def]
  exact DifferentiableAt.hasDerivAt ((hasPartialSndAt_iff F z).mp hF)

/-- Transport `HasPartialSndAt` along eventual vertical equality at `z.2`. -/
theorem congr_of_eventuallyEq {F G : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (hF : HasPartialSndAt F z)
    (h : (fun y ↦ F (z.1, y)) =ᶠ[𝓝 z.2] fun y ↦ G (z.1, y)) :
    HasPartialSndAt G z :=
  (hasPartialSndAt_iff G z).mpr
    (DifferentiableAt.congr_of_eventuallyEq ((hasPartialSndAt_iff F z).mp hF) h.symm)

/-- Transport `HasPartialSndAt` along agreement on an open set containing `z`. -/
theorem congrOn {F G : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} {z : ℝ × ℝ} (hF : HasPartialSndAt F z)
    (hU : IsOpen U) (hz : z ∈ U) (heq : EqOn F G U) : HasPartialSndAt G z := by
  refine hF.congr_of_eventuallyEq ?_
  have hmem : {y : ℝ | (z.1, y) ∈ U} ∈ 𝓝 z.2 :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hU.mem_nhds hz)
  filter_upwards [hmem] with y hy
  exact heq hy

end HasPartialSndAt

/-! ### 2. Iterated Slice Derivatives and Mixed Partial Orders -/

/-- Iterating `_root_.partialFst` `k` times computes the `k`-th horizontal slice derivative. -/
theorem partialFst_iterate_eq_iteratedDeriv (k : ℕ) (F : ℝ × ℝ → ℝ) (x y : ℝ) :
    (_root_.partialFst^[k] F) (x, y) = iteratedDeriv k (fun t ↦ F (t, y)) x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', _root_.partialFst_def, iteratedDeriv_succ]
    congr 1
    ext t
    exact ih t

/-- Iterating `_root_.partialSnd` `k` times computes the `k`-th vertical slice derivative. -/
theorem partialSnd_iterate_eq_iteratedDeriv (k : ℕ) (F : ℝ × ℝ → ℝ) (x y : ℝ) :
    (_root_.partialSnd^[k] F) (x, y) = iteratedDeriv k (fun t ↦ F (x, t)) y := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', _root_.partialSnd_def, iteratedDeriv_succ]
    congr 1
    ext t
    exact ih t

/-- A derivative of a function vanishing identically on an open interval `I` vanishes at every
`x₀ ∈ I`. -/
theorem eq_zero_of_hasDerivAt_eq_zero_on {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {F : ℝ → ℝ} (hF : ∀ x ∈ I, F x = 0) {x₀ d : ℝ} (hx₀ : x₀ ∈ I) (hd : HasDerivAt F d x₀) :
    d = 0 := by
  have hev : F =ᶠ[𝓝 x₀] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (isOpenInterval_mem_nhds hI hx₀) hF
  rw [← hd.deriv, hev.deriv_eq, deriv_const]

/-- `HasDerivAt` for the horizontal slice `t ↦ G (t, y)` from `DiffOrderOn 1`. -/
theorem hasDerivAt_slice_fst {I : Set ℝ} (hI : Real.IsOpenInterval I) {G : ℝ × ℝ → ℝ}
    {y : ℝ} (hG : DiffOrderOn 1 (fun t ↦ G (t, y)) I) {x : ℝ} (hx : x ∈ I) :
    HasDerivAt (fun t ↦ G (t, y)) (_root_.partialFst G (x, y)) x := by
  simpa only [_root_.partialFst_def] using hG.hasDerivAt hI le_rfl hx

/-- `HasDerivAt` for the vertical slice `t ↦ G (x, t)` from `DiffOrderOn 1`. -/
theorem hasDerivAt_slice_snd {I : Set ℝ} (hI : Real.IsOpenInterval I) {G : ℝ × ℝ → ℝ}
    {x : ℝ} (hG : DiffOrderOn 1 (fun t ↦ G (x, t)) I) {y : ℝ} (hy : y ∈ I) :
    HasDerivAt (fun t ↦ G (x, t)) (_root_.partialSnd G (x, y)) y := by
  simpa only [_root_.partialSnd_def] using hG.hasDerivAt hI le_rfl hy

/-- `HasDerivAt` for the horizontal slice of `_root_.partialFst G` from `DiffOrderOn 2`. -/
theorem hasDerivAt_partialFst_slice {I : Set ℝ} (hI : Real.IsOpenInterval I) {G : ℝ × ℝ → ℝ}
    {y : ℝ} (hG : DiffOrderOn 2 (fun t ↦ G (t, y)) I) {x : ℝ} (hx : x ∈ I) :
    HasDerivAt (fun t ↦ _root_.partialFst G (t, y)) ((_root_.partialFst^[2] G) (x, y)) x := by
  have h := hG.iteratedDeriv_succ hI (k := 1) (by omega) hx
  have heq : (fun t ↦ _root_.partialFst G (t, y)) = iteratedDeriv 1 (fun t ↦ G (t, y)) := by
    ext t
    rw [← partialFst_iterate_eq_iteratedDeriv 1 G t y, Function.iterate_one]
  rw [heq, partialFst_iterate_eq_iteratedDeriv 2 G x y]
  exact h

/-- `HasDerivAt` for the vertical slice of `_root_.partialSnd G` from `DiffOrderOn 2`. -/
theorem hasDerivAt_partialSnd_slice {I : Set ℝ} (hI : Real.IsOpenInterval I) {G : ℝ × ℝ → ℝ}
    {x : ℝ} (hG : DiffOrderOn 2 (fun t ↦ G (x, t)) I) {y : ℝ} (hy : y ∈ I) :
    HasDerivAt (fun t ↦ _root_.partialSnd G (x, t)) ((_root_.partialSnd^[2] G) (x, y)) y := by
  have h := hG.iteratedDeriv_succ hI (k := 1) (by omega) hy
  have heq : (fun t ↦ _root_.partialSnd G (x, t)) = iteratedDeriv 1 (fun t ↦ G (x, t)) := by
    ext t
    rw [← partialSnd_iterate_eq_iteratedDeriv 1 G x t, Function.iterate_one]
  rw [heq, partialSnd_iterate_eq_iteratedDeriv 2 G x y]
  exact h

/-- `HasDerivAt` for `deriv g` with value `iteratedDeriv 2 g x` from `DiffOrderOn 2 g I`. -/
theorem hasDerivAt_deriv_on {I : Set ℝ} (hI : Real.IsOpenInterval I) {g : ℝ → ℝ}
    (hg : DiffOrderOn 2 g I) {x : ℝ} (hx : x ∈ I) :
    HasDerivAt (deriv g) (iteratedDeriv 2 g x) x := by
  simpa only [iteratedDeriv_one] using hg.iteratedDeriv_succ hI (k := 1) (by omega) hx

/-- Existence of vertical slice differentiability of order `j` followed by horizontal slice
differentiability of order `i` on `U ⊆ ℝ × ℝ`. -/
def HasPartialOrdOn (i j : ℕ) (F : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  (∀ x : ℝ, DiffOrderOn j (fun y ↦ F (x, y)) {y : ℝ | (x, y) ∈ U}) ∧
    (∀ y : ℝ, DiffOrderOn i (fun x ↦ (_root_.partialSnd^[j] F) (x, y)) {x : ℝ | (x, y) ∈ U})

/-- Definitional equality for `HasPartialOrdOn`. -/
theorem hasPartialOrdOn_def (i j : ℕ) (F : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)) :
    HasPartialOrdOn i j F U =
      ((∀ x : ℝ, DiffOrderOn j (fun y ↦ F (x, y)) {y : ℝ | (x, y) ∈ U}) ∧
        (∀ y : ℝ, DiffOrderOn i (fun x ↦ (_root_.partialSnd^[j] F) (x, y))
          {x : ℝ | (x, y) ∈ U})) := by
  rfl

/-- Characterization of `HasPartialOrdOn`. -/
@[simp, grind =]
theorem hasPartialOrdOn_iff (i j : ℕ) (F : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)) :
    HasPartialOrdOn i j F U ↔
      (∀ x : ℝ, DiffOrderOn j (fun y ↦ F (x, y)) {y : ℝ | (x, y) ∈ U}) ∧
        (∀ y : ℝ, DiffOrderOn i (fun x ↦ (_root_.partialSnd^[j] F) (x, y))
          {x : ℝ | (x, y) ∈ U}) := by
  rfl

private lemma eqOn_iteratedDeriv_isOpen {S : Set ℝ} (hS : IsOpen S) {f g : ℝ → ℝ}
    (heq : EqOn f g S) (k : ℕ) : EqOn (iteratedDeriv k f) (iteratedDeriv k g) S := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using heq
  | succ k ih =>
    intro x hx
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    exact Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hS.mem_nhds hx) ih)

private lemma diffOrderOn_congrOn_isOpen {k : ℕ} {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : DiffOrderOn k f S) (hS : IsOpen S) (heq : EqOn f g S) : DiffOrderOn k g S := by
  rw [diffOrderOn_iff] at hf ⊢
  exact ⟨hf.1.congr (fun _ hx ↦ (heq hx).symm),
    fun j hj ↦ (hf.2 j hj).congr (fun _ hx ↦ (eqOn_iteratedDeriv_isOpen hS heq j hx).symm)⟩

private lemma iteratedDeriv_add_isOpen {S : Set ℝ} (hS : IsOpen S) {n k : ℕ} {f g : ℝ → ℝ}
    (hf : DiffOrderOn n f S) (hg : DiffOrderOn n g S) (hk : k ≤ n) {x : ℝ} (hx : x ∈ S) :
    iteratedDeriv k (fun t ↦ f t + g t) x = iteratedDeriv k f x + iteratedDeriv k g x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hkn : k < n := by omega
    have hfd : DifferentiableAt ℝ (iteratedDeriv k f) x :=
      (hf.differentiableOn_iteratedDeriv hkn).differentiableAt (hS.mem_nhds hx)
    have hgd : DifferentiableAt ℝ (iteratedDeriv k g) x :=
      (hg.differentiableOn_iteratedDeriv hkn).differentiableAt (hS.mem_nhds hx)
    have hev : iteratedDeriv k (fun t ↦ f t + g t) =ᶠ[𝓝 x]
        fun t ↦ iteratedDeriv k f t + iteratedDeriv k g t := by
      filter_upwards [hS.mem_nhds hx] with t ht
      exact ih (by omega) ht
    rw [iteratedDeriv_succ, hev.deriv_eq, deriv_fun_add hfd hgd,
      ← iteratedDeriv_succ, ← iteratedDeriv_succ]

private lemma eqOn_partialSnd_iterate_of_isOpen {F G : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (heq : EqOn F G U) (j : ℕ) :
    EqOn (_root_.partialSnd^[j] F) (_root_.partialSnd^[j] G) U := by
  rintro ⟨x, y⟩ hxy
  rw [partialSnd_iterate_eq_iteratedDeriv, partialSnd_iterate_eq_iteratedDeriv]
  exact eqOn_iteratedDeriv_isOpen (hU.preimage (continuous_const.prodMk continuous_id))
    (fun t ht ↦ heq ht) j hxy

namespace HasPartialOrdOn

/-- Restrict `HasPartialOrdOn` to a subset. -/
theorem mono {i j : ℕ} {F : ℝ × ℝ → ℝ} {U V : Set (ℝ × ℝ)} (hF : HasPartialOrdOn i j F U)
    (hVU : V ⊆ U) : HasPartialOrdOn i j F V := by
  rw [hasPartialOrdOn_iff] at hF ⊢
  exact ⟨fun x ↦ (hF.1 x).mono (fun _ hy ↦ hVU hy), fun y ↦ (hF.2 y).mono (fun _ hx ↦ hVU hx)⟩

/-- Weaken the horizontal differentiation order `i` to `m ≤ i`. -/
theorem of_le_fst {m i j : ℕ} {F : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hF : HasPartialOrdOn i j F U) (hmi : m ≤ i) : HasPartialOrdOn m j F U := by
  rw [hasPartialOrdOn_iff] at hF ⊢
  exact ⟨hF.1, fun y ↦ (hF.2 y).of_le hmi⟩

/-- Transport `HasPartialOrdOn` along agreement on an open set `U`. -/
theorem congrOn {i j : ℕ} {F G : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hF : HasPartialOrdOn i j F U)
    (hU : IsOpen U) (heq : EqOn F G U) : HasPartialOrdOn i j G U := by
  rw [hasPartialOrdOn_iff] at hF ⊢
  refine ⟨fun x ↦ diffOrderOn_congrOn_isOpen (hF.1 x) ?_ (fun y hy ↦ heq hy),
    fun y ↦ diffOrderOn_congrOn_isOpen (hF.2 y) ?_ ?_⟩
  · exact hU.preimage (continuous_const.prodMk continuous_id)
  · exact hU.preimage (continuous_id.prodMk continuous_const)
  · intro x hx
    exact eqOn_partialSnd_iterate_of_isOpen hU heq j hx

end HasPartialOrdOn

/-- Extract `HasPartialFstAt (_root_.partialSnd^[j] F) z` from `HasPartialOrdOn i j F U`
on an open set `U` when `1 ≤ i`. -/
theorem hasPartialFstAt_of_hasPartialOrdOn {i j : ℕ} {F : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hi : 1 ≤ i) (hF : HasPartialOrdOn i j F U) {z : ℝ × ℝ} (hz : z ∈ U) :
    HasPartialFstAt (_root_.partialSnd^[j] F) z := by
  rw [hasPartialOrdOn_iff] at hF
  rw [hasPartialFstAt_iff]
  have hS : IsOpen {x : ℝ | (x, z.2) ∈ U} := hU.preimage (continuous_id.prodMk continuous_const)
  exact ((hF.2 z.2).differentiableOn hi).differentiableAt (hS.mem_nhds hz)

/-- Extract `HasPartialSndAt F z` from `HasPartialOrdOn i j F U` on an open set `U`
when `1 ≤ j`. -/
theorem hasPartialSndAt_of_hasPartialOrdOn {i j : ℕ} {F : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hj : 1 ≤ j) (hF : HasPartialOrdOn i j F U) {z : ℝ × ℝ} (hz : z ∈ U) :
    HasPartialSndAt F z := by
  rw [hasPartialOrdOn_iff] at hF
  rw [hasPartialSndAt_iff]
  have hS : IsOpen {y : ℝ | (z.1, y) ∈ U} := hU.preimage (continuous_const.prodMk continuous_id)
  exact ((hF.1 z.1).differentiableOn hj).differentiableAt (hS.mem_nhds hz)

/-- Separate `i`-times differentiability implies `HasPartialOrdOn i 0`. -/
theorem IsSeparatelyDiffOrderOn.hasPartialOrdOn_zero {i : ℕ} {F : ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ)} (hF : IsSeparatelyDiffOrderOn i F U) :
    HasPartialOrdOn i 0 F U := by
  rw [isSeparatelyDiffOrderOn_iff] at hF
  rw [hasPartialOrdOn_iff]
  exact ⟨fun x ↦ (hF.2 x).of_le (Nat.zero_le i), fun y ↦ hF.1 y⟩

/-! ### 3. Open-Set Congruence, Additivity, and Coordinate-Sum Derivatives -/

/-- Congruence of mixed iterated partial derivatives for functions agreeing on an open set. -/
theorem partialFst_iterate_partialSnd_iterate_congrOn {F G : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (heq : EqOn F G U) (i j : ℕ) {p : ℝ × ℝ} (hp : p ∈ U) :
    (_root_.partialFst^[i] (_root_.partialSnd^[j] F)) p =
      (_root_.partialFst^[i] (_root_.partialSnd^[j] G)) p := by
  rcases p with ⟨x, y⟩
  rw [partialFst_iterate_eq_iteratedDeriv, partialFst_iterate_eq_iteratedDeriv]
  exact eqOn_iteratedDeriv_isOpen (hU.preimage (continuous_id.prodMk continuous_const))
    (fun t ht ↦ eqOn_partialSnd_iterate_of_isOpen hU heq j ht) i hp

/-- Additivity of mixed iterated partial derivatives on an open set `U`. -/
theorem partialFst_iterate_partialSnd_iterate_add_on {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {i j : ℕ} {F G : ℝ × ℝ → ℝ} (hF : HasPartialOrdOn i j F U)
    (hG : HasPartialOrdOn i j G U) {p : ℝ × ℝ} (hp : p ∈ U) :
    (_root_.partialFst^[i] (_root_.partialSnd^[j] (fun q ↦ F q + G q))) p =
      (_root_.partialFst^[i] (_root_.partialSnd^[j] F)) p +
        (_root_.partialFst^[i] (_root_.partialSnd^[j] G)) p := by
  rw [hasPartialOrdOn_iff] at hF hG
  rcases p with ⟨x, y⟩
  have hSnd : EqOn (_root_.partialSnd^[j] (fun q ↦ F q + G q))
      (fun q ↦ (_root_.partialSnd^[j] F) q + (_root_.partialSnd^[j] G) q) U := by
    rintro ⟨a, b⟩ hab
    dsimp only
    rw [partialSnd_iterate_eq_iteratedDeriv, partialSnd_iterate_eq_iteratedDeriv,
      partialSnd_iterate_eq_iteratedDeriv]
    exact iteratedDeriv_add_isOpen (hU.preimage (continuous_const.prodMk continuous_id))
      (hF.1 a) (hG.1 a) le_rfl hab
  have hFst : (_root_.partialFst^[i] (_root_.partialSnd^[j] (fun q ↦ F q + G q))) (x, y) =
      (_root_.partialFst^[i]
        (fun q ↦ (_root_.partialSnd^[j] F) q + (_root_.partialSnd^[j] G) q)) (x, y) := by
    rw [partialFst_iterate_eq_iteratedDeriv, partialFst_iterate_eq_iteratedDeriv]
    exact eqOn_iteratedDeriv_isOpen (hU.preimage (continuous_id.prodMk continuous_const))
      (fun t ht ↦ hSnd ht) i hp
  rw [hFst, partialFst_iterate_eq_iteratedDeriv, partialFst_iterate_eq_iteratedDeriv,
    partialFst_iterate_eq_iteratedDeriv]
  exact iteratedDeriv_add_isOpen (hU.preimage (continuous_id.prodMk continuous_const))
    (hF.2 y) (hG.2 y) le_rfl hp

/-- First horizontal partial derivative of a sum on an open set `U`. -/
theorem partialFst_add_on {U : Set (ℝ × ℝ)} (hU : IsOpen U) {F G : ℝ × ℝ → ℝ}
    (hF : HasPartialOrdOn 1 0 F U) (hG : HasPartialOrdOn 1 0 G U) {p : ℝ × ℝ} (hp : p ∈ U) :
    _root_.partialFst (fun q ↦ F q + G q) p = _root_.partialFst F p + _root_.partialFst G p :=
  partialFst_iterate_partialSnd_iterate_add_on hU hF hG hp

/-- First vertical partial derivative of a sum on an open set `U`. -/
theorem partialSnd_add_on {U : Set (ℝ × ℝ)} (hU : IsOpen U) {F G : ℝ × ℝ → ℝ}
    (hF : HasPartialOrdOn 0 1 F U) (hG : HasPartialOrdOn 0 1 G U) {p : ℝ × ℝ} (hp : p ∈ U) :
    _root_.partialSnd (fun q ↦ F q + G q) p = _root_.partialSnd F p + _root_.partialSnd G p :=
  partialFst_iterate_partialSnd_iterate_add_on hU hF hG hp

/-- Mixed partial derivative `∂₁∂₂` of a sum on an open set `U`. -/
theorem partialFst_partialSnd_add_on {U : Set (ℝ × ℝ)} (hU : IsOpen U) {F G : ℝ × ℝ → ℝ}
    (hF : HasPartialOrdOn 1 1 F U) (hG : HasPartialOrdOn 1 1 G U) {p : ℝ × ℝ} (hp : p ∈ U) :
    _root_.partialFst (_root_.partialSnd (fun q ↦ F q + G q)) p =
      _root_.partialFst (_root_.partialSnd F) p + _root_.partialFst (_root_.partialSnd G) p :=
  partialFst_iterate_partialSnd_iterate_add_on hU hF hG hp

/-- Third-order mixed partial derivative `∂₁²∂₂` of a sum on an open set `U`. -/
theorem partialFst_two_partialSnd_add_on {U : Set (ℝ × ℝ)} (hU : IsOpen U) {F G : ℝ × ℝ → ℝ}
    (hF : HasPartialOrdOn 2 1 F U) (hG : HasPartialOrdOn 2 1 G U) {p : ℝ × ℝ} (hp : p ∈ U) :
    (_root_.partialFst^[2] (_root_.partialSnd (fun q ↦ F q + G q))) p =
      (_root_.partialFst^[2] (_root_.partialSnd F)) p +
        (_root_.partialFst^[2] (_root_.partialSnd G)) p :=
  partialFst_iterate_partialSnd_iterate_add_on hU hF hG hp

/-- Fourth-order mixed partial derivative `∂₁²∂₂²` of a sum on an open set `U`. -/
theorem partialFst_two_partialSnd_two_add_on {U : Set (ℝ × ℝ)} (hU : IsOpen U) {F G : ℝ × ℝ → ℝ}
    (hF : HasPartialOrdOn 2 2 F U) (hG : HasPartialOrdOn 2 2 G U) {p : ℝ × ℝ} (hp : p ∈ U) :
    (_root_.partialFst^[2] (_root_.partialSnd^[2] (fun q ↦ F q + G q))) p =
      (_root_.partialFst^[2] (_root_.partialSnd^[2] F)) p +
        (_root_.partialFst^[2] (_root_.partialSnd^[2] G)) p :=
  partialFst_iterate_partialSnd_iterate_add_on hU hF hG hp

/-- First horizontal partial derivative of `(x, y) ↦ x + y` equals `1`. -/
theorem partialFst_add_fst_snd (p : ℝ × ℝ) :
    _root_.partialFst (fun z : ℝ × ℝ ↦ z.1 + z.2) p = 1 := by
  rw [_root_.partialFst_def]
  exact ((hasDerivAt_id p.1).add (hasDerivAt_const p.1 p.2)).deriv.trans (add_zero 1)

/-- First vertical partial derivative of `(x, y) ↦ x + y` equals `1`. -/
theorem partialSnd_add_fst_snd (p : ℝ × ℝ) :
    _root_.partialSnd (fun z : ℝ × ℝ ↦ z.1 + z.2) p = 1 := by
  rw [_root_.partialSnd_def]
  exact ((hasDerivAt_const p.2 p.1).add (hasDerivAt_id p.2)).deriv.trans (zero_add 1)

/-- Mixed partial derivative `∂₁∂₂` of `(x, y) ↦ x + y` equals `0`. -/
theorem partialFst_partialSnd_add_fst_snd (p : ℝ × ℝ) :
    _root_.partialFst (_root_.partialSnd (fun z : ℝ × ℝ ↦ z.1 + z.2)) p = 0 := by
  have heq : _root_.partialSnd (fun z : ℝ × ℝ ↦ z.1 + z.2) = fun _ ↦ (1 : ℝ) :=
    funext partialSnd_add_fst_snd
  rw [heq, _root_.partialFst_const]

/-- Third-order mixed partial derivative `∂₁²∂₂` of `(x, y) ↦ x + y` equals `0`. -/
theorem partialFst_two_partialSnd_add_fst_snd (p : ℝ × ℝ) :
    (_root_.partialFst^[2] (_root_.partialSnd (fun z : ℝ × ℝ ↦ z.1 + z.2))) p = 0 := by
  have heq : _root_.partialSnd (fun z : ℝ × ℝ ↦ z.1 + z.2) = fun _ ↦ (1 : ℝ) :=
    funext partialSnd_add_fst_snd
  have h0 : _root_.partialFst (fun _ : ℝ × ℝ ↦ (1 : ℝ)) = fun _ ↦ (0 : ℝ) :=
    funext (_root_.partialFst_const 1)
  rw [Function.iterate_succ_apply', Function.iterate_one, heq, h0, _root_.partialFst_const]

/-- Fourth-order mixed partial derivative `∂₁²∂₂²` of `(x, y) ↦ x + y` equals `0`. -/
theorem partialFst_two_partialSnd_two_add_fst_snd (p : ℝ × ℝ) :
    (_root_.partialFst^[2] (_root_.partialSnd^[2] (fun z : ℝ × ℝ ↦ z.1 + z.2))) p = 0 := by
  have h1 : _root_.partialSnd (fun z : ℝ × ℝ ↦ z.1 + z.2) = fun _ ↦ (1 : ℝ) :=
    funext partialSnd_add_fst_snd
  have h2 : (_root_.partialSnd^[2] (fun z : ℝ × ℝ ↦ z.1 + z.2)) = fun _ ↦ (0 : ℝ) := by
    ext q
    rw [Function.iterate_succ_apply', Function.iterate_one, h1, _root_.partialSnd_const]
  have h0 : _root_.partialFst (fun _ : ℝ × ℝ ↦ (0 : ℝ)) = fun _ ↦ (0 : ℝ) :=
    funext (_root_.partialFst_const 0)
  rw [Function.iterate_succ_apply', Function.iterate_one, h2, h0, _root_.partialFst_const]

end

end Papers.arxiv_2303_10997
