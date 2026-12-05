module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Syamantak Das, Tanmoy Paul, "A study on various generalizations of Generalized centers $(GC)$ in
   Banach spaces", arXiv:2311.15818 (v2), https://arxiv.org/abs/2311.15818, DOI:
   https://doi.org/10.1080/02331934.2024.2410253#d1e328. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.MeasureTheory.Function.BochnerMartingale
public import PaperLib.MeasureTheory.VectorMeasure.RadonNikodym
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Papers.arxiv_2311_15818.Defs
public import Papers.arxiv_2311_15818.LEmbeddedCenters

import PaperLib.MeasureTheory.Function.BochnerBidualProjection
import PaperLib.MeasureTheory.Function.BochnerCompactness
import PaperLib.MeasureTheory.Function.BochnerUniformIntegrability
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Papers.arxiv_2311_15818.WeakStarCenters

/-!
# Restricted Centers via Bochner Duality, Radon–Nikodým, and Dunford Compactness

This module formalizes **Theorem 3.9 (`\label{T2}`)**, **Theorem 3.10 (`\label{T14}`)**, and
the Dunford necessity observation (`main.tex` lines 584–595) of Das and Paul (`arXiv:2311.15818v2`):

* **Theorem 3.9 (`\label{T2}`)**: For a finite measure space $(\Omega, \Sigma, \mu)$, a normed
  space $X$ whose dual $X^*$ has the Radon–Nikodým property, $F \in \mathcal{B}(L_1(\Sigma, X^*))$,
  and a monotone coercive radius functional $f$ with $r_f(\cdot, F)$ weak-$*$ lower
  semicontinuous on $L_1(\Sigma, X^*)^{**}$, $\mathrm{Cent}_{L_1(\Sigma', X^*)}^f(F) \neq \emptyset$
  for every sub-$\sigma$-algebra $\Sigma' \subseteq \Sigma$ (`theorem_3_9`, repairing the missing
  `^f` typo in the published statement; `theorem_3_9_chebyshev_ne_f_center` exhibits why `^f`
  cannot be dropped).
* **Theorem 3.10 (`\label{T14}`) and necessity**: Dunford's characterization of relative weak
  compactness in $L_1(\mu, X)$ for reflexive $X$ (`theorem_3_10`), together with the necessity
  direction for arbitrary normed spaces (`theorem_3_10_necessity`, `main.tex` line 595).

## Main declarations

* `theorem_3_9`, `theorem_3_9_chebyshev_ne_f_center`
* `theorem_3_10`, `theorem_3_10_necessity`

## Source correspondence

* `main.tex` (`arXiv:2311.15818v2`), Section 3:
  - Theorem 3.9 (`\label{T2}`, lines 586–588): `theorem_3_9` (with witness
    `theorem_3_9_chebyshev_ne_f_center`; see `README.md` for the omitted `^f` superscript note).
  - Theorem 3.10 (`\label{T14}`, lines 592–594) and line 595: `theorem_3_10`,
    `theorem_3_10_necessity`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology WeakDual
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2311_15818

/-! ### Theorem 3.9 (`\label{T2}`) -/

section Theorem39

universe u v

private lemma radiusFun_proj_le_bidualLiftFun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : StrongDual ℝ (StrongDual ℝ E) →L[ℝ] E) (hP_norm : ‖P‖ ≤ 1)
    (hP_inv : ∀ x : E, P (NormedSpace.inclusionInDoubleDual ℝ E x) = x)
    {F : Set E} (hF_bdd : Bornology.IsBounded F) {f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ}
    (hf_mono : IsMonotoneRadiusFun f) (Φ : StrongDual ℝ (StrongDual ℝ E)) :
    radiusFun F f (P Φ) ≤
      radiusFun (NormedSpace.inclusionInDoubleDual ℝ E '' F) (bidualLiftFun F f) Φ := by
  have hjF_bdd : Bornology.IsBounded (NormedSpace.inclusionInDoubleDual ℝ E '' F) := by
    change Bornology.IsBounded (⇑(NormedSpace.inclusionInDoubleDualLi ℝ (E := E)) '' F)
    exact (NormedSpace.inclusionInDoubleDualLi ℝ (E := E)).lipschitzWith.isBounded_image hF_bdd
  rw [radiusFun_def, radiusFun_def]
  change f (distProfile (P Φ) F) ≤
    linIsomLiftFun (NormedSpace.inclusionInDoubleDualLi ℝ) F f
      (distProfile Φ (NormedSpace.inclusionInDoubleDualLi ℝ '' F))
  rw [linIsomLiftFun_apply]
  refine hf_mono (distProfile_nonneg _ _) fun a ↦ ?_
  change distProfile (P Φ) F a ≤
    distProfile Φ (NormedSpace.inclusionInDoubleDual ℝ E '' F)
      ⟨NormedSpace.inclusionInDoubleDual ℝ E a.1, ⟨a.1, a.2, rfl⟩⟩
  rw [distProfile_apply hF_bdd, distProfile_apply hjF_bdd]
  have hPa : P (NormedSpace.inclusionInDoubleDual ℝ E a.1) = a.1 := hP_inv a.1
  change ‖P Φ - a.1‖ ≤ ‖Φ - NormedSpace.inclusionInDoubleDual ℝ E a.1‖
  calc ‖P Φ - a.1‖ = ‖P (Φ - NormedSpace.inclusionInDoubleDual ℝ E a.1)‖ := by rw [map_sub, hPa]
    _ ≤ ‖P‖ * ‖Φ - NormedSpace.inclusionInDoubleDual ℝ E a.1‖ := P.le_opNorm _
    _ ≤ 1 * ‖Φ - NormedSpace.inclusionInDoubleDual ℝ E a.1‖ :=
        mul_le_mul_of_nonneg_right hP_norm (norm_nonneg _)
    _ = ‖Φ - NormedSpace.inclusionInDoubleDual ℝ E a.1‖ := one_mul _

/-- **Theorem 3.9** (`\label{T2}`, `main.tex` lines 584–588, with missing `^f` repaired): Let `X`
be a normed space whose dual `StrongDual ℝ X` has the Radon–Nikodým property and `(Ω, Σ, μ)` a
finite measure space. For every sub-σ-algebra `Σ' ≤ Σ`, every `F ∈ ℬ(L_1(Σ, X*))`, and every
monotone, coercive functional `f : ℓ_∞(F) → ℝ_{≥ 0}` such that `r_f(·, F)` is weak-$*$ lower
semicontinuous on `L_1(Σ, X*)^{**}`, `Cent_{L_1(Σ', X*)}^f(F) ≠ ∅`. -/
theorem theorem_3_9 {Ω : Type u} [m0 : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hRNP : MeasureTheory.HasRadonNikodymProperty.{0, v, u} ℝ (StrongDual ℝ X))
    (hm' : {m' : MeasurableSpace Ω // m' ≤ m0})
    {F : Set (Lp (StrongDual ℝ X) 1 μ)}
    (hF : F ∈ nonemptyClosedBoundedSubsets (Lp (StrongDual ℝ X) 1 μ))
    {f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ}
    (hf_mono : IsMonotoneRadiusFun f) (hf_coerc : IsCoerciveRadiusFun f)
    (hf_lsc : LowerSemicontinuous
      (fun φ : WeakDual ℝ (StrongDual ℝ (Lp (StrongDual ℝ X) 1 μ)) ↦
        radiusFun (NormedSpace.inclusionInDoubleDual ℝ (Lp (StrongDual ℝ X) 1 μ) '' F)
          (bidualLiftFun F f) (WeakDual.toStrongDual φ))) :
    (restrictedCenters
      (lpMeas (StrongDual ℝ X) ℝ hm'.1 1 μ : Set (Lp (StrongDual ℝ X) 1 μ)) F f).Nonempty := by
  let M' : Submodule ℝ (Lp (StrongDual ℝ X) 1 μ) := lpMeas (StrongDual ℝ X) ℝ hm'.1 1 μ
  let Y_bar : Submodule ℝ (StrongDual ℝ (StrongDual ℝ (Lp (StrongDual ℝ X) 1 μ))) :=
    bidualStrongSubmodule M'
  have hF_bdd : Bornology.IsBounded F := (mem_nonemptyClosedBoundedSubsets_iff.mp hF).2.2
  obtain ⟨Φ₀, hΦ₀_mem, hΦ₀_min⟩ := proposition_3_4 Y_bar
    (isClosed_preimage_bidualStrongSubmodule M')
    (image_mem_nonemptyClosedBoundedSubsets (NormedSpace.inclusionInDoubleDualLi ℝ) hF)
    (linIsomLiftFun_isMonotoneRadiusFun (NormedSpace.inclusionInDoubleDualLi ℝ) hf_mono)
    (linIsomLiftFun_isCoerciveRadiusFun (NormedSpace.inclusionInDoubleDualLi ℝ) hf_coerc)
    hf_lsc
  let Q : StrongDual ℝ (StrongDual ℝ (StrongDual ℝ X)) →L[ℝ] StrongDual ℝ X :=
    ContinuousLinearMap.precomp ℝ (NormedSpace.inclusionInDoubleDual ℝ X)
  have hQ_norm : ‖Q‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun Φ ↦ ?_
    rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Φ) fun x ↦ ?_
    have hj_norm : ‖NormedSpace.inclusionInDoubleDual ℝ X x‖ = ‖x‖ :=
      (NormedSpace.inclusionInDoubleDualLi ℝ (E := X)).norm_map x
    calc |Φ (NormedSpace.inclusionInDoubleDual ℝ X x)|
        ≤ ‖Φ‖ * ‖NormedSpace.inclusionInDoubleDual ℝ X x‖ := Φ.le_opNorm _
      _ = ‖Φ‖ * ‖x‖ := by rw [hj_norm]
  have hQ_inv : ∀ φ : StrongDual ℝ X,
      Q (NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ X) φ) = φ := fun φ ↦ by
    ext x; rfl
  let P := MeasureTheory.bochnerL1BidualProj μ Q hQ_norm hQ_inv hRNP
  have hg₀_mem : P Φ₀ ∈ M' :=
    MeasureTheory.bochnerL1BidualProj_mem_lpMeas_of_mem_closure μ Q hQ_norm hQ_inv hRNP hm'.2
      (toWeakDual_mem_closure_of_mem_bidualStrongSubmodule hΦ₀_mem)
  have hrad_le := radiusFun_proj_le_bidualLiftFun P
    (MeasureTheory.norm_bochnerL1BidualProj_le μ Q hQ_norm hQ_inv hRNP)
    (MeasureTheory.bochnerL1BidualProj_inclusionInDoubleDual μ Q hQ_norm hQ_inv hRNP)
    hF_bdd hf_mono Φ₀
  have hbdd_bar := bddBelow_radiusFun_image_of_isMonotoneRadiusFun
    (Y_bar : Set (StrongDual ℝ (StrongDual ℝ (Lp (StrongDual ℝ X) 1 μ))))
    (linIsomLiftFun_isMonotoneRadiusFun (NormedSpace.inclusionInDoubleDualLi ℝ) hf_mono)
  refine ⟨P Φ₀, (mem_restrictedCenters_iff_of_monotone hf_mono).mpr ⟨hg₀_mem, fun y hy ↦ ?_⟩⟩
  calc radiusFun F f (P Φ₀)
      ≤ radiusFun (NormedSpace.inclusionInDoubleDual ℝ (Lp (StrongDual ℝ X) 1 μ) '' F)
          (bidualLiftFun F f) Φ₀ := hrad_le
    _ = restrictedRadius
          (Y_bar : Set (StrongDual ℝ (StrongDual ℝ (Lp (StrongDual ℝ X) 1 μ))))
          (NormedSpace.inclusionInDoubleDual ℝ (Lp (StrongDual ℝ X) 1 μ) '' F)
          (bidualLiftFun F f) := hΦ₀_min
    _ ≤ radiusFun (NormedSpace.inclusionInDoubleDual ℝ (Lp (StrongDual ℝ X) 1 μ) '' F)
          (bidualLiftFun F f) (NormedSpace.inclusionInDoubleDual ℝ (Lp (StrongDual ℝ X) 1 μ) y) :=
        restrictedRadius_le_radiusFun hbdd_bar
          (inclusionInDoubleDual_mem_bidualStrongSubmodule M' hy)
    _ = radiusFun F f y := radiusFun_bidualLiftFun_inclusionInDoubleDual hF_bdd f y

private lemma radiusFun_bidualLiftFun_two_point {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) (f : lp (fun _ : ({a, b} : Set E) ↦ ℝ) ⊤ → ℝ)
    (hf : ∀ ψ : lp (fun _ : ({a, b} : Set E) ↦ ℝ) ⊤,
      f ψ = 3 * ψ ⟨a, Set.mem_insert a {b}⟩ + ψ ⟨b, Set.mem_insert_of_mem a rfl⟩)
    (Φ : StrongDual ℝ (StrongDual ℝ E)) :
    radiusFun (NormedSpace.inclusionInDoubleDual ℝ E '' ({a, b} : Set E))
        (bidualLiftFun ({a, b} : Set E) f) Φ =
      3 * ‖Φ - NormedSpace.inclusionInDoubleDual ℝ E a‖ +
        ‖Φ - NormedSpace.inclusionInDoubleDual ℝ E b‖ := by
  have hjF_bdd : Bornology.IsBounded
      (⇑(NormedSpace.inclusionInDoubleDualLi ℝ (E := E)) '' ({a, b} : Set E)) :=
    (NormedSpace.inclusionInDoubleDualLi ℝ (E := E)).lipschitzWith.isBounded_image
      (Set.toFinite _).isBounded
  rw [radiusFun_def]
  change linIsomLiftFun (NormedSpace.inclusionInDoubleDualLi ℝ) {a, b} f
    (distProfile Φ (⇑(NormedSpace.inclusionInDoubleDualLi ℝ (E := E)) '' ({a, b} : Set E))) = _
  rw [linIsomLiftFun_apply, hf]
  have heq (x : E) (hx : x ∈ ({a, b} : Set E)) :
      distProfile Φ (⇑(NormedSpace.inclusionInDoubleDualLi ℝ (E := E)) '' ({a, b} : Set E))
        ⟨NormedSpace.inclusionInDoubleDualLi ℝ x, ⟨x, hx, rfl⟩⟩ =
        ‖Φ - NormedSpace.inclusionInDoubleDual ℝ E x‖ := by
    rw [distProfile_apply hjF_bdd]
    rfl
  rw [heq a (Set.mem_insert a {b}), heq b (Set.mem_insert_of_mem a rfl)]

/-- **Formalization-note witness for Theorem 3.9 (`\label{T2}`, `main.tex` line 587)**: Under all
hypotheses of Theorem 3.9 (`Ω = Unit`, `μ = dirac ()`, `X = ℝ`, `Σ' = ⊤`), there exist
`F ∈ ℬ(L_1(μ, X*))` and a monotone coercive `f` with `r_f(·, F)` weak-$*$ lower semicontinuous
such that `Cent_{L_1(Σ', X^*)}^f(F)` contains `0` while `0 ∉ Cent_{L_1(Σ', X^*)}(F)`, showing that
omitting the superscript `^f` in the published conclusion changes the center set. -/
theorem theorem_3_9_chebyshev_ne_f_center :
    ∃ (μ : Measure Unit) (_ : IsFiniteMeasure μ)
      (F : Set (Lp (StrongDual ℝ ℝ) 1 μ)) (f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ),
      MeasureTheory.HasRadonNikodymProperty.{0, 0, 0} ℝ (StrongDual ℝ ℝ) ∧
      F ∈ nonemptyClosedBoundedSubsets (Lp (StrongDual ℝ ℝ) 1 μ) ∧
      IsNonnegRadiusFun f ∧
      IsMonotoneRadiusFun f ∧
      IsCoerciveRadiusFun f ∧
      LowerSemicontinuous
        (fun φ : WeakDual ℝ (StrongDual ℝ (Lp (StrongDual ℝ ℝ) 1 μ)) ↦
          radiusFun (NormedSpace.inclusionInDoubleDual ℝ (Lp (StrongDual ℝ ℝ) 1 μ) '' F)
            (bidualLiftFun F f) (WeakDual.toStrongDual φ)) ∧
      (0 : Lp (StrongDual ℝ ℝ) 1 μ) ∈ restrictedCenters
        (lpMeas (StrongDual ℝ ℝ) ℝ (⊤ : MeasurableSpace Unit) 1 μ :
          Set (Lp (StrongDual ℝ ℝ) 1 μ)) F f ∧
      (0 : Lp (StrongDual ℝ ℝ) 1 μ) ∉ restrictedChebyshevCenters
        (lpMeas (StrongDual ℝ ℝ) ℝ (⊤ : MeasurableSpace Unit) 1 μ :
          Set (Lp (StrongDual ℝ ℝ) 1 μ)) F := by
  classical
  let μ : Measure Unit := Measure.dirac ()
  let iso : StrongDual ℝ ℝ ≃ₗᵢ[ℝ] ℝ :=
    { toFun := fun φ ↦ φ 1
      invFun := fun r ↦ r • ContinuousLinearMap.id ℝ ℝ
      left_inv := fun φ ↦ by ext; simp
      right_inv := fun r ↦ by simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun φ ↦ by
        refine le_antisymm ?_ ?_
        · simpa [Real.norm_eq_abs] using φ.le_opNorm 1
        · refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun x ↦ ?_
          have h1 : φ x = x * φ 1 := by
            have := map_smul φ x (1 : ℝ)
            simpa [smul_eq_mul, mul_comm] using this
          rw [h1]
          simp_rw [Real.norm_eq_abs]
          rw [abs_mul, mul_comm]
          rfl }
  have hRNP : MeasureTheory.HasRadonNikodymProperty.{0, 0, 0} ℝ (StrongDual ℝ ℝ) :=
    (MeasureTheory.HasRadonNikodymProperty.linearIsometryEquiv_iff iso).mpr
      MeasureTheory.hasRadonNikodymProperty_real
  let e₁ : StrongDual ℝ ℝ := ContinuousLinearMap.id ℝ ℝ
  let e₂ : StrongDual ℝ ℝ := 2 • ContinuousLinearMap.id ℝ ℝ
  have he₁_norm : ‖e₁‖ = 1 := ContinuousLinearMap.norm_id
  have he₂_norm : ‖e₂‖ = 2 := by
    rw [← iso.norm_map]
    simp [e₂, iso]
  have hnorm_const (x : StrongDual ℝ ℝ) : ‖Lp.const 1 μ x‖ = ‖x‖ := by
    rw [L1.norm_eq_integral_norm,
      integral_congr_ae ((Lp.coeFn_const 1 μ x).mono fun ω hω ↦ by rw [hω])]
    simp [μ]
  let c₀ : Lp (StrongDual ℝ ℝ) 1 μ := 0
  let c₁ : Lp (StrongDual ℝ ℝ) 1 μ := Lp.const 1 μ e₁
  let c₂ : Lp (StrongDual ℝ ℝ) 1 μ := Lp.const 1 μ e₂
  have hc₁_norm : ‖c₁‖ = 1 := (hnorm_const e₁).trans he₁_norm
  have hc₂_norm : ‖c₂‖ = 2 := (hnorm_const e₂).trans he₂_norm
  have hc₀_ne_c₂ : c₀ ≠ c₂ := fun h ↦ by
    have h0 : ‖c₀‖ = 0 := norm_zero
    rw [h, hc₂_norm] at h0
    norm_num at h0
  let F : Set (Lp (StrongDual ℝ ℝ) 1 μ) := {c₀, c₂}
  have hF_mem : F ∈ nonemptyClosedBoundedSubsets (Lp (StrongDual ℝ ℝ) 1 μ) :=
    mem_nonemptyClosedBoundedSubsets_iff.mpr
      ⟨⟨c₀, by simp [F]⟩, (Set.toFinite F).isClosed, (Set.toFinite F).isBounded⟩
  have hF_bdd : Bornology.IsBounded F := (Set.toFinite F).isBounded
  let p₀ : F := ⟨c₀, by simp [F]⟩
  let p₂ : F := ⟨c₂, by simp [F]⟩
  let f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ := fun φ ↦ 3 * φ p₀ + φ p₂
  have hf_mono : IsMonotoneRadiusFun f := fun φ₁ φ₂ _ hle ↦ by
    dsimp [f]; linarith [hle p₀, hle p₂]
  have hf_coerc : IsCoerciveRadiusFun f := by
    intro R
    refine ⟨max R 0, fun φ hφ hnorm ↦ ?_⟩
    have hle_sum : ‖φ‖ ≤ f φ := by
      refine lp.norm_le_of_forall_le (by dsimp [f]; linarith [hφ p₀, hφ p₂]) fun a ↦ ?_
      rw [Real.norm_of_nonneg (hφ a)]
      rcases a with ⟨y, hy⟩
      simp only [F, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · change φ p₀ ≤ 3 * φ p₀ + φ p₂; linarith [hφ p₀, hφ p₂]
      · change φ p₂ ≤ 3 * φ p₀ + φ p₂; linarith [hφ p₀, hφ p₂]
    exact (le_max_left R 0).trans (hnorm.trans hle_sum)
  have hf_lsc : LowerSemicontinuous
      (fun φ : WeakDual ℝ (StrongDual ℝ (Lp (StrongDual ℝ ℝ) 1 μ)) ↦
        radiusFun (NormedSpace.inclusionInDoubleDual ℝ (Lp (StrongDual ℝ ℝ) 1 μ) '' F)
          (bidualLiftFun F f) (WeakDual.toStrongDual φ)) := by
    let j := NormedSpace.inclusionInDoubleDual ℝ (Lp (StrongDual ℝ ℝ) 1 μ)
    have heq : (fun φ : WeakDual ℝ (StrongDual ℝ (Lp (StrongDual ℝ ℝ) 1 μ)) ↦
          radiusFun (j '' F) (bidualLiftFun F f) (WeakDual.toStrongDual φ)) =
        fun φ ↦ 3 * ‖WeakDual.toStrongDual φ - j c₀‖ + ‖WeakDual.toStrongDual φ - j c₂‖ := by
      ext φ
      exact radiusFun_bidualLiftFun_two_point c₀ c₂ f (fun _ ↦ rfl) (WeakDual.toStrongDual φ)
    rw [heq]
    refine LowerSemicontinuous.add ?_ (lowerSemicontinuous_weakDual_norm_sub (j c₂))
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro r
    have hpre : {φ : WeakDual ℝ (StrongDual ℝ (Lp (StrongDual ℝ ℝ) 1 μ)) |
        3 * ‖WeakDual.toStrongDual φ - j c₀‖ ≤ r} =
        {φ : WeakDual ℝ (StrongDual ℝ (Lp (StrongDual ℝ ℝ) 1 μ)) |
          ‖WeakDual.toStrongDual φ - j c₀‖ ≤ r / 3} := by
      ext φ; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
    change IsClosed {φ : WeakDual ℝ (StrongDual ℝ (Lp (StrongDual ℝ ℝ) 1 μ)) |
      3 * ‖WeakDual.toStrongDual φ - j c₀‖ ≤ r}
    rw [hpre]
    exact (lowerSemicontinuous_weakDual_norm_sub (j c₀)).isClosed_preimage (r / 3)
  let M_top : Set (Lp (StrongDual ℝ ℝ) 1 μ) :=
    (lpMeas (StrongDual ℝ ℝ) ℝ (⊤ : MeasurableSpace Unit) 1 μ : Set (Lp (StrongDual ℝ ℝ) 1 μ))
  have hM_univ : M_top = Set.univ := by
    ext g
    simp only [M_top, SetLike.mem_coe, Set.mem_univ, iff_true]
    exact mem_lpMeas_iff_aestronglyMeasurable.mpr
      ⟨fun _ ↦ g (), @stronglyMeasurable_const Unit _ (⊤ : MeasurableSpace Unit) _ (g ()),
        Filter.Eventually.of_forall fun ω ↦ by cases ω; rfl⟩
  have hf_formula (x : Lp (StrongDual ℝ ℝ) 1 μ) :
      radiusFun F f x = 3 * ‖x - c₀‖ + ‖x - c₂‖ := by
    rw [radiusFun_def]
    dsimp only [f]
    rw [distProfile_apply hF_bdd, distProfile_apply hF_bdd]
  have hc₀_cent : c₀ ∈ restrictedCenters M_top F f := by
    refine (mem_restrictedCenters_iff_of_monotone hf_mono).mpr
      ⟨hM_univ ▸ Set.mem_univ c₀, fun y _ ↦ ?_⟩
    rw [hf_formula c₀, hf_formula y, sub_self, norm_zero, mul_zero, zero_add, zero_sub, norm_neg,
      hc₂_norm]
    have htri : ‖c₂‖ ≤ ‖y - c₀‖ + ‖y - c₂‖ := by
      have := norm_add_le (y - c₀) (c₂ - y)
      rwa [show (y - c₀) + (c₂ - y) = c₂ - c₀ by abel, show c₀ = 0 from rfl, sub_zero,
        norm_sub_rev c₂ y] at this
    have hnonneg : 0 ≤ ‖y - c₀‖ := norm_nonneg _
    linarith [hc₂_norm]
  have hc₀_not_cheb : c₀ ∉ restrictedChebyshevCenters M_top F := by
    intro hmem
    rw [restrictedChebyshevCenters_def, restrictedWeightedCenters_def] at hmem
    have hmin := ((mem_restrictedCenters_iff_of_monotone
      (isMonotoneRadiusFun_weightedSupFun (F := F) (fun _ ↦ zero_le_one))).mp hmem).2
      c₁ (hM_univ ▸ Set.mem_univ c₁)
    have hr0 : radiusFun F (weightedSupFun F (unitWeight F)) c₀ = 2 := by
      rw [← weightedRadius_def, ← chebyshevRadius_def, chebyshevRadius_eq_sSup c₀ hF_bdd]
      refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) ?_
      · rintro _ ⟨⟨y, hy⟩, rfl⟩
        simp only [F, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl <;> simp [c₀, hc₂_norm]
      · exact le_csSup ⟨2, by rintro _ ⟨⟨y, hy⟩, rfl⟩; rcases hy with rfl | rfl <;>
          simp [c₀, hc₂_norm]⟩ ⟨p₂, by simp [c₀, p₂, hc₂_norm]⟩
    have hc₁_sub : ‖c₁ - c₂‖ = 1 := by
      have h_eq : c₁ - c₂ = -c₁ := by
        apply Lp.ext
        filter_upwards [Lp.coeFn_sub c₁ c₂, Lp.coeFn_neg c₁,
          Lp.coeFn_const 1 μ e₁, Lp.coeFn_const 1 μ e₂] with ω hsub hneg h1 h2
        rw [hsub, Pi.sub_apply, hneg, Pi.neg_apply, h1, h2]
        ext; simp [e₁, e₂, two_smul]
      rw [h_eq, norm_neg, hc₁_norm]
    have hr1 : radiusFun F (weightedSupFun F (unitWeight F)) c₁ = 1 := by
      rw [← weightedRadius_def, ← chebyshevRadius_def, chebyshevRadius_eq_sSup c₁ hF_bdd]
      refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) ?_
      · rintro _ ⟨⟨y, hy⟩, rfl⟩
        simp only [F, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl <;> simp [c₀, hc₁_norm, hc₁_sub]
      · exact le_csSup ⟨1, by rintro _ ⟨⟨y, hy⟩, rfl⟩; rcases hy with rfl | rfl <;>
          simp [c₀, hc₁_norm, hc₁_sub]⟩ ⟨p₀, by simp [p₀, c₀, hc₁_norm]⟩
    linarith
  have hf_nonneg : IsNonnegRadiusFun f := fun φ hφ ↦ by
    dsimp only [f]
    linarith [hφ p₀, hφ p₂]
  exact ⟨μ, inferInstance, F, f, hRNP, hF_mem, hf_nonneg, hf_mono, hf_coerc, hf_lsc, hc₀_cent,
    hc₀_not_cheb⟩

end Theorem39

/-! ### Dunford's Theorem (Theorem 3.10) and Necessity (`main.tex` line 595) -/

section Theorem310

/-- **Theorem 3.10** (`\label{T14}`, `main.tex` lines 592–594, Dunford's theorem): If `X` is a
reflexive Banach space and `(Ω, Σ, μ)` is a finite measure space, then `K ⊆ L_1(μ, X)` is
relatively weakly compact if and only if `K` is norm-bounded and uniformly integrable. -/
theorem theorem_3_10 {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (K : Set (Lp X 1 μ)) :
    IsCompact (closure (toWeakSpace ℝ (Lp X 1 μ) '' K)) ↔
      Bornology.IsBounded K ∧ UniformIntegrable (fun f : K ↦ (f.1 : Ω → X)) 1 μ :=
  MeasureTheory.Lp.isCompact_closure_toWeakSpace_iff_of_isReflexive hX K

/-- **Necessity in Dunford's theorem** (`main.tex` line 595, generalized to arbitrary measures):
For any real normed space `X` and measure space `(Ω, Σ, μ)`, every relatively weakly compact subset
`K ⊆ L_1(μ, X)` is norm-bounded and uniformly integrable. -/
theorem theorem_3_10_necessity {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set (Lp X 1 μ)}
    (hK : IsCompact (closure (toWeakSpace ℝ (Lp X 1 μ) '' K))) :
    Bornology.IsBounded K ∧ UniformIntegrable (fun f : K ↦ (f.1 : Ω → X)) 1 μ :=
  MeasureTheory.Lp.isBounded_and_uniformIntegrable_of_isCompact_closure_toWeakSpace hK

end Theorem310

end Papers.arxiv_2311_15818
