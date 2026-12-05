module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asuman Güven Aksoy, Daniel Akech Thiong,
   "Equality in Degrees of Compactness: Schauder's Theorem and s-numbers", arXiv:2306.03629,
   https://arxiv.org/abs/2306.03629. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_03629.Defs
public import PaperLib.Analysis.OperatorIdeal.SymmApproximation
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
public import TauCeti.Analysis.Normed.Lp.Dual

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Diagonal
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.MinMax

/-!
# Hilbert-Space Uniqueness, Dual Factorizations, and Nuclear Schemes for arXiv:2306.03629

Formalization of the remaining compiled examples and duality remarks in Aksoy and Thiong
(`arXiv:2306.03629`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2306_03629.isOneIndexedSFunction_eq_singularValue_of_hilbert`,
  `Papers.arxiv_2306_03629.isOneIndexedSFunction_diagonalCLM`: uniqueness of every
  $1$-indexed $s$-function on operators between Hilbert spaces (`s T n = T.singularValue (n - 1)`)
  and its specialization to `lp.diagonalCLM` on `ℓ₂(ℕ, 𝕜)` (`main.tex:129-130`).
* `Papers.arxiv_2306_03629.fromLpOneUnitBall_strongDual_eq`,
  `Papers.arxiv_2306_03629.precomp_fromLpOneUnitBall_eq`: canonical factorizations
  `Q_{Y*} = J_Y^* ∘ K` and `Q_X^* = e ∘ P₀ ∘ J_{X*}` via
  `ContinuousLinearMap.lpOneUnitBallToDualLpInfty` and
  `ContinuousLinearMap.restrictLpInftyDoubleDual` (`main.tex:632-635`).
* `Papers.arxiv_2306_03629.IsWeakDualLp`, `Papers.arxiv_2306_03629.IsPNuclear`,
  `Papers.arxiv_2306_03629.pNuclearSubmodule`, `Papers.arxiv_2306_03629.isPNuclear_mono`,
  `Papers.arxiv_2306_03629.pNuclearScheme`: $p$-nuclear operators, monotonicity in $p$, and the
  $n$-nuclear generalized approximation scheme on `E →L[𝕜] E`.
* `Papers.arxiv_2306_03629.IsStableNuclearExponentSeq`,
  `Papers.arxiv_2306_03629.isStableNuclearExponentSeq_natSucc`,
  `Papers.arxiv_2306_03629.IsPowerSeriesNuclear`,
  `Papers.arxiv_2306_03629.powerSeriesNuclearSubmodule`,
  `Papers.arxiv_2306_03629.powerSeriesNuclearScheme`: $\Lambda_\infty(\alpha)$-nuclear operators
  for a stable nuclear exponent sequence, witness $a_n = n + 1$, and the $\Lambda_\infty(a^k)$
  approximation scheme.

## Source correspondence

From `main.tex` (`arXiv:2306.03629`):
* Section 1 (`main.tex:129-130`): `isOneIndexedSFunction_eq_singularValue_of_hilbert`,
  `isOneIndexedSFunction_diagonalCLM`.
* Section 3, Example 3.2(2) (`main.tex:348`): `IsPNuclear`, `pNuclearSubmodule`,
  `isPNuclear_mono`, `pNuclearScheme`.
* Section 3, Example 3.2(3) (`main.tex:349-350`): `IsStableNuclearExponentSeq`,
  `isStableNuclearExponentSeq_natSucc`, `IsPowerSeriesNuclear`, `powerSeriesNuclearSubmodule`,
  `powerSeriesNuclearScheme`.
* Section 3, Remark `rem1`(b),(c) (`main.tex:632-635`): `fromLpOneUnitBall_strongDual_eq`,
  `precomp_fromLpOneUnitBall_eq`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Remark `rem1`(a),(d).
-/

public section

open Filter PaperLib Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2306_03629

universe u v

/-! ### 1. Uniqueness of `s`-Functions on Hilbert Spaces and Diagonal Operators (`main.tex:129-30`)
-/

section HilbertDiagonal

variable {𝕜 : Type u} [RCLike 𝕜]

/-- **Uniqueness of `1`-indexed `s`-functions on Hilbert spaces (`main.tex:129`)**: for every
`1`-indexed $s$-function `s`, every Hilbert space `H₁`, every inner product space `H₂`, and every
`T : H₁ →L[𝕜] H₂`, `s T n = T.singularValue (n - 1)` for `1 ≤ n`. -/
theorem isOneIndexedSFunction_eq_singularValue_of_hilbert
    {s : TauCeti.SNumbers.SNumberFamily 𝕜} (hs : IsOneIndexedSFunction 𝕜 s)
    {H₁ H₂ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
    (T : H₁ →L[𝕜] H₂) {n : ℕ} (hn : 1 ≤ n) :
    s T n = T.singularValue (n - 1) := by
  have hle_sing : s T n ≤ T.singularValue (n - 1) :=
    ContinuousLinearMap.le_singularValue_iff.mpr fun L hL ↦ by
      have h := hs.add_le L (T - L) hn le_rfl
      rwa [add_sub_cancel, Nat.add_sub_cancel, hs.eq_zero_of_rank_lt hn
        (hL.trans_lt (Nat.cast_lt.mpr (Nat.sub_lt hn zero_lt_one))), hs.norm_one, zero_add] at h
  refine le_antisymm hle_sing ?_
  by_contra! hlt
  have hlt_real : (s T n : ℝ) < (T.singularValue (n - 1) : ℝ) := NNReal.coe_lt_coe.mpr hlt
  obtain ⟨c, hrc, v, hv, hvs⟩ :=
    TauCeti.hasMinMaxLowerBound_iff.mp TauCeti.HasMinMaxLowerBound.of_completeSpace
      T (n - 1) (NNReal.coe_nonneg _) hlt_real
  have hnpos : n - 1 + 1 = n := Nat.sub_add_cancel hn
  let v' : Fin n → H₁ := v ∘ Fin.cast hnpos.symm
  have hv' : LinearIndependent 𝕜 v' := hv.comp _ (Fin.cast_injective _)
  let V : Submodule 𝕜 H₁ := Submodule.span 𝕜 (Set.range v')
  have hV_eq : V = Submodule.span 𝕜 (Set.range v) := by
    have hrange : Set.range v' = Set.range v := by
      ext x
      simp only [Set.mem_range, v', Function.comp_apply]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨Fin.cast hnpos.symm i, hi⟩,
        fun ⟨j, hj⟩ ↦ ⟨Fin.cast hnpos j, by simpa using hj⟩⟩
    dsimp [V]
    rw [hrange]
  have : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range v')
  have hfin : Module.finrank 𝕜 V = n := by
    rw [finrank_span_eq_card hv', Fintype.card_fin]
  let b : OrthonormalBasis (Fin n) 𝕜 V := (stdOrthonormalBasis 𝕜 V).reindex (finCongr hfin)
  let eV : EuclideanSpace 𝕜 (Fin n) ≃ₗᵢ[𝕜] V := b.repr.symm
  let K : EuclideanSpace 𝕜 (Fin n) →L[𝕜] H₁ :=
    V.subtypeL.comp eV.toLinearIsometry.toContinuousLinearMap
  have hK_norm : ‖K‖₊ ≤ 1 := by
    change ‖V.subtypeL.comp eV.toLinearIsometry.toContinuousLinearMap‖₊ ≤ 1
    refine (ContinuousLinearMap.opNNNorm_comp_le _ _).trans ?_
    have h1 : ‖V.subtypeL‖ ≤ 1 := V.norm_subtypeL_le
    have h2 : ‖eV.toLinearIsometry.toContinuousLinearMap‖ ≤ 1 :=
      eV.toLinearIsometry.norm_toContinuousLinearMap_le
    exact_mod_cast (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hc_pos : 0 < c := (NNReal.coe_nonneg (s T n)).trans_lt hrc
  let A : EuclideanSpace 𝕜 (Fin n) →L[𝕜] H₂ := T.comp K
  have hA_coercive : ∀ u : EuclideanSpace 𝕜 (Fin n), c * ‖u‖ ≤ ‖A u‖ := fun u ↦ by
    have hKu : K u ∈ Submodule.span 𝕜 (Set.range v) := by
      rw [← hV_eq]
      exact (eV u).2
    have hnorm : ‖K u‖ = ‖u‖ := by
      change ‖((eV u : V) : H₁)‖ = ‖u‖
      exact eV.norm_map u
    simpa [A, hnorm] using hvs (K u) hKu
  let W : Submodule 𝕜 H₂ := LinearMap.range A.toLinearMap
  have hW_fd : FiniteDimensional 𝕜 W :=
    Module.Finite.of_surjective A.toLinearMap.rangeRestrict (LinearMap.surjective_rangeRestrict _)
  have : CompleteSpace W := FiniteDimensional.completeSpace 𝕜 W
  let A₀ : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] W := A.toLinearMap.rangeRestrict
  have hA₀_inj : Function.Injective A₀ := fun u₁ u₂ hu ↦ by
    have hzero : A (u₁ - u₂) = 0 := by
      have h1 : (A₀ u₁ : H₂) = (A₀ u₂ : H₂) := congrArg Subtype.val hu
      change A u₁ = A u₂ at h1
      rw [map_sub, h1, sub_self]
    have hle : c * ‖u₁ - u₂‖ ≤ 0 := by simpa [hzero] using hA_coercive (u₁ - u₂)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hle hc_pos))
  let A₀Equiv : EuclideanSpace 𝕜 (Fin n) ≃ₗ[𝕜] W :=
    LinearEquiv.ofBijective A₀ ⟨hA₀_inj, LinearMap.surjective_rangeRestrict _⟩
  let Ainv : W →L[𝕜] EuclideanSpace 𝕜 (Fin n) := A₀Equiv.symm.toContinuousLinearMap
  have hAinv_norm : ‖Ainv‖ ≤ c⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc_pos.le) fun w ↦ ?_
    let u := A₀Equiv.symm w
    have hAu : A u = (w : H₂) := congrArg Subtype.val (A₀Equiv.apply_symm_apply w)
    have hc_le : c * ‖u‖ ≤ ‖w‖ := by
      calc c * ‖u‖ ≤ ‖A u‖ := hA_coercive u
        _ = ‖(w : H₂)‖ := by rw [hAu]
    have h1 : ‖Ainv w‖ = ‖u‖ := rfl
    rw [h1, inv_mul_eq_div, le_div_iff₀ hc_pos]
    linarith
  let P := W.orthogonalProjectionOnto
  have hP_norm : ‖P‖ ≤ 1 := W.orthogonalProjectionOnto_norm_le
  let R : H₂ →L[𝕜] EuclideanSpace 𝕜 (Fin n) := Ainv.comp P
  have hR_norm : (‖R‖₊ : ℝ) ≤ c⁻¹ := by
    change ‖Ainv.comp P‖ ≤ c⁻¹
    exact (ContinuousLinearMap.opNorm_comp_le Ainv P).trans
      ((mul_le_mul_of_nonneg_right hAinv_norm (norm_nonneg P)).trans
        (mul_le_of_le_one_right (inv_nonneg.mpr hc_pos.le) hP_norm))
  have hid : R ∘L T ∘L K = ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin n)) := by
    refine ContinuousLinearMap.ext fun u ↦ ?_
    change Ainv (W.orthogonalProjectionOnto (A u)) = u
    have hmem : A u ∈ W := ⟨u, rfl⟩
    have hP_self : W.orthogonalProjectionOnto (A u) = ⟨A u, hmem⟩ :=
      W.orthogonalProjectionOnto_mem_subspace_eq_self ⟨A u, hmem⟩
    rw [hP_self]
    change A₀Equiv.symm (A₀ u) = u
    exact A₀Equiv.symm_apply_apply u
  have hcomp := hs.comp_comp_le R T K hn
  rw [hid, hs.id_euclidean n hn] at hcomp
  have h1 : (1 : ℝ) ≤ c⁻¹ * (s T n : ℝ) * 1 := by
    have hcomp' : (1 : ℝ) ≤ (‖R‖₊ : ℝ) * (s T n : ℝ) * (‖K‖₊ : ℝ) := by exact_mod_cast hcomp
    have hK_real : (‖K‖₊ : ℝ) ≤ 1 := hK_norm
    exact hcomp'.trans (mul_le_mul (mul_le_mul_of_nonneg_right hR_norm (NNReal.coe_nonneg _))
      hK_real (NNReal.coe_nonneg _) (mul_nonneg (inv_nonneg.mpr hc_pos.le) (NNReal.coe_nonneg _)))
  rw [mul_one, ← div_eq_inv_mul, le_div_iff₀ hc_pos, one_mul] at h1
  linarith

/-- Every `1`-indexed $s$-function satisfies `s_n(D_d) = d (n - 1)` for the `TauCeti` diagonal
operator `lp.diagonalCLM (p := 2) (lp.ofAntitone 𝕜 ...)` on `ℓ₂(ℕ, 𝕜)` (`main.tex:129-130`). -/
theorem isOneIndexedSFunction_diagonalCLM {s : TauCeti.SNumbers.SNumberFamily 𝕜}
    (hs : IsOneIndexedSFunction 𝕜 s) (d : ℕ → ℝ) (hd0 : ∀ k, 0 ≤ d k) (hd : Antitone d)
    {n : ℕ} (hn : 1 ≤ n) :
    (s (lp.diagonalCLM (p := 2)
      (lp.ofAntitone 𝕜 (c := fun k ↦ (d k).toNNReal)
        (fun _ _ h ↦ Real.toNNReal_mono (hd h)))) n : ℝ) =
      d (n - 1) := by
  have hc : Antitone (fun k ↦ (d k).toNNReal) := fun _ _ h ↦ Real.toNNReal_mono (hd h)
  have h1 := isOneIndexedSFunction_eq_singularValue_of_hilbert hs
    (lp.diagonalCLM (p := 2) (lp.ofAntitone 𝕜 hc)) hn
  have h2 : (lp.diagonalCLM (p := 2) (lp.ofAntitone 𝕜 hc)).singularValue (n - 1) =
      (d (n - 1)).toNNReal :=
    lp.singularValue_diagonalCLM_ofAntitone hc (n - 1)
  rw [h1, h2]
  exact Real.coe_toNNReal _ (hd0 _)

end HilbertDiagonal

/-! ### 2. Remark `rem1`(b),(c): Canonical Surjection and Embedding Identities (`main.tex:632-5`) -/

section DualFactorizations

variable {𝕜 : Type u} [RCLike 𝕜]

/-- Canonical dual factorization `Q_{Y*} = J_Y^* ∘ K` where
`K = ContinuousLinearMap.lpOneUnitBallToDualLpInfty 𝕜 Y` satisfies `‖K‖₊ ≤ 1` (`main.tex:632`). -/
theorem fromLpOneUnitBall_strongDual_eq (Y : Type v) [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] :
    NormedSpace.fromLpOneUnitBall 𝕜 (StrongDual 𝕜 Y) =
      (ContinuousLinearMap.precomp 𝕜
        (NormedSpace.toLpInftyUnitBall 𝕜 Y).toContinuousLinearMap).comp
        (ContinuousLinearMap.lpOneUnitBallToDualLpInfty (𝕜 := 𝕜) Y) :=
  ContinuousLinearMap.fromLpOneUnitBall_strongDual_eq Y

/-- Canonical dual factorization `Q_X^* = e ∘ P₀ ∘ J_{X*}` where
`P₀ = ContinuousLinearMap.restrictLpInftyDoubleDual 𝕜 X` satisfies `‖P₀‖₊ ≤ 1`
(`main.tex:633-634`). -/
theorem precomp_fromLpOneUnitBall_eq (X : Type v) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] :
    (ContinuousLinearMap.precomp 𝕜 (NormedSpace.fromLpOneUnitBall 𝕜 X) :
        StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 (lp (fun _ : Metric.closedBall (0 : X) 1 ↦ 𝕜) 1)) =
      ((lp.dualEquiv 𝕜 (Metric.closedBall (0 : X) 1) ⊤ 1
          ENNReal.one_ne_top).toLinearIsometry.toContinuousLinearMap.comp
        (ContinuousLinearMap.restrictLpInftyDoubleDual (𝕜 := 𝕜) X)).comp
        (NormedSpace.toLpInftyUnitBall 𝕜 (StrongDual 𝕜 X)).toContinuousLinearMap :=
  ContinuousLinearMap.precomp_fromLpOneUnitBall_eq X

end DualFactorizations

/-! ### 3. `p`-Nuclear and Power-Series Nuclear Approximation Schemes (`main.tex:348-350`) -/

section NuclearSchemes

private def interleave {α : Type*} (u v : ℕ → α) (k : ℕ) : α :=
  if k % 2 = 0 then u (k / 2) else v (k / 2)

private lemma hasSum_interleave {G : Type*} [AddCommMonoid G] [TopologicalSpace G]
    [ContinuousAdd G] {u v : ℕ → G} {su sv : G} (hu : HasSum u su) (hv : HasSum v sv) :
    HasSum (interleave u v) (su + sv) := by
  let g0 : ℕ → G := fun k ↦ if k % 2 = 0 then u (k / 2) else 0
  let g1 : ℕ → G := fun k ↦ if k % 2 = 1 then v (k / 2) else 0
  have hg0 : HasSum g0 su := by
    have hinj : Function.Injective (fun n : ℕ ↦ 2 * n) := fun a b (h : 2 * a = 2 * b) ↦ by omega
    refine (hinj.hasSum_iff (f := g0) ?_).mp ?_
    · intro k hk
      have hmod : k % 2 ≠ 0 :=
        fun h0 ↦ hk ⟨k / 2, show (fun n : ℕ ↦ 2 * n) (k / 2) = k by dsimp; omega⟩
      simp [g0, hmod]
    · convert hu using 1
      ext n
      simp [g0]
  have hg1 : HasSum g1 sv := by
    have hinj : Function.Injective (fun n : ℕ ↦ 2 * n + 1) :=
      fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega
    refine (hinj.hasSum_iff (f := g1) ?_).mp ?_
    · intro k hk
      have hmod : k % 2 ≠ 1 := fun h1 ↦
        hk ⟨k / 2, show (fun n : ℕ ↦ 2 * n + 1) (k / 2) = k by dsimp; omega⟩
      simp [g1, hmod]
    · convert hv using 1
      ext n
      have h1 : (2 * n + 1) % 2 = 1 := by omega
      have h2 : (2 * n + 1) / 2 = n := by omega
      simp [g1, h1, h2]
  have heq : interleave u v = g0 + g1 := by
    ext k
    change interleave u v k = g0 k + g1 k
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [interleave, g0, g1, hk]
  rw [heq]
  exact hg0.add hg1

private lemma summable_interleave {u v : ℕ → ℝ} (hu : Summable u) (hv : Summable v) :
    Summable (interleave u v) :=
  (hasSum_interleave hu.hasSum hv.hasSum).summable

private lemma tsum_interleave {u v : ℕ → ℝ} (hu : Summable u) (hv : Summable v) :
    ∑' k : ℕ, interleave u v k = (∑' n, u n) + (∑' n, v n) :=
  (hasSum_interleave hu.hasSum hv.hasSum).tsum_eq

/-- Dual-weak `ℓ_{p'}` sequence condition appearing in Pietsch's definition of `p`-nuclear
operators (`1 ≤ p < ∞`). -/
def IsWeakDualLp (𝕜 : Type*) [RCLike 𝕜] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (p : ℝ) (y : ℕ → F) (C : ℝ≥0) : Prop :=
  if p = 1 then ∀ i : ℕ, ‖y i‖ ≤ C
  else ∀ b : StrongDual 𝕜 F, ‖b‖ ≤ 1 →
    Summable (fun i : ℕ ↦ ‖b (y i)‖ ^ (p / (p - 1))) ∧
      ∑' i : ℕ, ‖b (y i)‖ ^ (p / (p - 1)) ≤ (C : ℝ) ^ (p / (p - 1))

/-- An operator `T : E →L[𝕜] F` is `p`-nuclear (`1 ≤ p < ∞`, Pietsch *Operator Ideals* §18.1) if
it admits a series representation `T x = ∑' i, a i x • y i` with `(‖a i‖) ∈ ℓ_p` and `(y i)`
weakly `ℓ_{p'}`. -/
def IsPNuclear (𝕜 : Type*) [RCLike 𝕜] {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (p : ℝ) (T : E →L[𝕜] F) : Prop :=
  ∃ (a : ℕ → StrongDual 𝕜 E) (y : ℕ → F) (C : ℝ≥0),
    Summable (fun i : ℕ ↦ ‖a i‖ ^ p) ∧ IsWeakDualLp 𝕜 p y C ∧
      ∀ x : E, HasSum (fun i : ℕ ↦ a i x • y i) (T x)

private lemma rpow_conj_ge_one {p : ℝ} (hp : 1 < p) : 1 ≤ p / (p - 1) :=
  (one_le_div (sub_pos.mpr hp)).mpr (by linarith)

private lemma isWeakDualLp_zero {𝕜 : Type*} [RCLike 𝕜] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {p : ℝ} (hp1 : 1 ≤ p) :
    IsWeakDualLp 𝕜 (F := F) p (fun _ ↦ 0) 0 := by
  dsimp [IsWeakDualLp]
  split_ifs with hp
  · intro _; simp
  · have hp_gt : 1 < p := lt_of_le_of_ne hp1 (Ne.symm hp)
    have hq_pos : 0 < p / (p - 1) := lt_of_lt_of_le zero_lt_one (rpow_conj_ge_one hp_gt)
    intro b _
    simp [Real.zero_rpow hq_pos.ne']

private lemma isWeakDualLp_smul {𝕜 : Type*} [RCLike 𝕜] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {p : ℝ} (hp1 : 1 ≤ p) (c : 𝕜) {y : ℕ → F} {C : ℝ≥0}
    (hy : IsWeakDualLp 𝕜 p y C) :
    IsWeakDualLp 𝕜 p (fun i ↦ c • y i) (‖c‖₊ * C) := by
  dsimp [IsWeakDualLp] at hy ⊢
  split_ifs with hp
  · simp only [hp, ↓reduceIte] at hy
    intro i
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hy i) (norm_nonneg c)
  · simp only [hp, ↓reduceIte] at hy
    have hp_gt : 1 < p := lt_of_le_of_ne hp1 (Ne.symm hp)
    have hq_nonneg : 0 ≤ p / (p - 1) := le_trans zero_le_one (rpow_conj_ge_one hp_gt)
    intro b hb
    obtain ⟨hs, hsum⟩ := hy b hb
    have heq : (fun i : ℕ ↦ ‖b (c • y i)‖ ^ (p / (p - 1))) =
        fun i : ℕ ↦ ‖c‖ ^ (p / (p - 1)) * ‖b (y i)‖ ^ (p / (p - 1)) := by
      ext i
      rw [map_smul, norm_smul, Real.mul_rpow (norm_nonneg c) (norm_nonneg _)]
    rw [heq]
    refine ⟨hs.mul_left _, ?_⟩
    rw [tsum_mul_left, Real.mul_rpow (norm_nonneg c) C.coe_nonneg]
    exact mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg (norm_nonneg c) _)

private lemma isWeakDualLp_interleave {𝕜 : Type*} [RCLike 𝕜] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {p : ℝ} (hp1 : 1 ≤ p) {y₁ y₂ : ℕ → F} {C₁ C₂ : ℝ≥0}
    (hy₁ : IsWeakDualLp 𝕜 p y₁ C₁) (hy₂ : IsWeakDualLp 𝕜 p y₂ C₂) :
    IsWeakDualLp 𝕜 p (interleave y₁ y₂) (C₁ + C₂) := by
  dsimp [IsWeakDualLp] at hy₁ hy₂ ⊢
  split_ifs with hp
  · simp only [hp, ↓reduceIte] at hy₁ hy₂
    intro k
    dsimp [interleave]
    split_ifs
    · exact (hy₁ (k / 2)).trans (by simp)
    · exact (hy₂ (k / 2)).trans (by simp)
  · simp only [hp, ↓reduceIte] at hy₁ hy₂
    have hp_gt : 1 < p := lt_of_le_of_ne hp1 (Ne.symm hp)
    have hq_ge : 1 ≤ p / (p - 1) := rpow_conj_ge_one hp_gt
    intro b hb
    obtain ⟨hs₁, hsum₁⟩ := hy₁ b hb
    obtain ⟨hs₂, hsum₂⟩ := hy₂ b hb
    have heq : (fun k : ℕ ↦ ‖b (interleave y₁ y₂ k)‖ ^ (p / (p - 1))) =
        interleave (fun i ↦ ‖b (y₁ i)‖ ^ (p / (p - 1)))
          (fun i ↦ ‖b (y₂ i)‖ ^ (p / (p - 1))) := by
      ext k
      dsimp [interleave]
      split_ifs <;> rfl
    rw [heq]
    refine ⟨summable_interleave hs₁ hs₂, ?_⟩
    rw [tsum_interleave hs₁ hs₂]
    exact (add_le_add hsum₁ hsum₂).trans
      (Real.add_rpow_le_rpow_add C₁.coe_nonneg C₂.coe_nonneg hq_ge)

/-- The `𝕜`-submodule of `p`-nuclear operators in `E →L[𝕜] F` for `1 ≤ p < ∞`. -/
def pNuclearSubmodule (𝕜 : Type*) [RCLike 𝕜] (E F : Type*) [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {p : ℝ} (hp : 1 ≤ p) :
    Submodule 𝕜 (E →L[𝕜] F) where
  carrier := {T : E →L[𝕜] F | IsPNuclear 𝕜 p T}
  zero_mem' := ⟨fun _ ↦ 0, fun _ ↦ 0, 0, by simp [Real.zero_rpow (by linarith : p ≠ 0)],
    isWeakDualLp_zero hp, fun x ↦ by simp⟩
  add_mem' := by
    rintro S T ⟨a₁, y₁, C₁, ha₁, hy₁, hS⟩ ⟨a₂, y₂, C₂, ha₂, hy₂, hT⟩
    refine ⟨interleave a₁ a₂, interleave y₁ y₂, C₁ + C₂, ?_,
      isWeakDualLp_interleave hp hy₁ hy₂, fun x ↦ ?_⟩
    · have heq : (fun k : ℕ ↦ ‖interleave a₁ a₂ k‖ ^ p) =
          interleave (fun i ↦ ‖a₁ i‖ ^ p) (fun i ↦ ‖a₂ i‖ ^ p) := by
        ext k
        dsimp [interleave]
        split_ifs <;> rfl
      rw [heq]
      exact summable_interleave ha₁ ha₂
    · have heq : (fun k : ℕ ↦ interleave a₁ a₂ k x • interleave y₁ y₂ k) =
          interleave (fun i ↦ a₁ i x • y₁ i) (fun i ↦ a₂ i x • y₂ i) := by
        ext k
        dsimp [interleave]
        split_ifs <;> rfl
      rw [heq]
      exact hasSum_interleave (hS x) (hT x)
  smul_mem' := by
    rintro c T ⟨a, y, C, ha, hy, hT⟩
    refine ⟨a, fun i ↦ c • y i, ‖c‖₊ * C, ha, isWeakDualLp_smul hp c hy, fun x ↦ ?_⟩
    have heq : (fun i : ℕ ↦ a i x • (c • y i)) = fun i ↦ c • (a i x • y i) := by
      ext i
      exact smul_comm _ _ _
    rw [heq]
    exact (hT x).const_smul c

/-- Membership characterization for `pNuclearSubmodule`. -/
@[simp]
theorem mem_pNuclearSubmodule_iff (𝕜 : Type*) [RCLike 𝕜] (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {p : ℝ} (hp : 1 ≤ p) (T : E →L[𝕜] F) :
    T ∈ pNuclearSubmodule 𝕜 E F hp ↔ IsPNuclear 𝕜 p T :=
  Iff.rfl

/-- Inclusion `N_p(E, F) ≤ N_q(E, F)` for `1 ≤ p ≤ q < ∞` (`main.tex:348`). -/
theorem isPNuclear_mono {𝕜 : Type*} [RCLike 𝕜] {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {p q : ℝ} (hp1 : 1 ≤ p)
    (hpq : p ≤ q) {T : E →L[𝕜] F} (hT : IsPNuclear 𝕜 p T) : IsPNuclear 𝕜 q T := by
  classical
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · exact hT
  have hq1 : 1 < q := lt_of_le_of_lt hp1 hlt
  have hq0 : q ≠ 0 := by linarith
  rcases hT with ⟨a, y, C, ha, hy, hsum⟩
  let r : ℕ → ℝ := fun i ↦ if a i = 0 then 0 else ‖a i‖ ^ (1 - p / q)
  let a' : ℕ → StrongDual 𝕜 E := fun i ↦
    if a i = 0 then 0 else ((‖a i‖ ^ (p / q - 1) : ℝ) : 𝕜) • a i
  let y' : ℕ → F := fun i ↦ (r i : 𝕜) • y i
  have ha'_norm : ∀ i : ℕ, ‖a' i‖ ^ q = ‖a i‖ ^ p := fun i ↦ by
    by_cases hai : a i = 0
    · simp [a', hai, Real.zero_rpow (by linarith : p ≠ 0), Real.zero_rpow hq0]
    · have hpos : 0 < ‖a i‖ := norm_pos_iff.mpr hai
      have hr : ‖a' i‖ = ‖a i‖ ^ (p / q) := by
        dsimp [a']
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hai, norm_smul, RCLike.norm_ofReal,
          abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
        calc ‖a i‖ ^ (p / q - 1) * ‖a i‖
            = ‖a i‖ ^ (p / q - 1) * ‖a i‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = ‖a i‖ ^ (p / q - 1 + 1) := (Real.rpow_add hpos _ _).symm
          _ = ‖a i‖ ^ (p / q) := by ring_nf
      rw [hr, ← Real.rpow_mul hpos.le, div_mul_cancel₀ p hq0]
  have ha' : Summable fun i ↦ ‖a' i‖ ^ q := by
    simpa only [ha'_norm] using ha
  have hterm : ∀ (x : E) (i : ℕ), a' i x • y' i = a i x • y i := fun x i ↦ by
    by_cases hai : a i = 0
    · simp [a', r, y', hai]
    · have hpos : 0 < ‖a i‖ := norm_pos_iff.mpr hai
      dsimp [a', r, y']
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hai, ite_eq_right_iff.mpr fun h ↦ absurd h hai,
        smul_apply, smul_eq_mul, smul_smul, mul_assoc, mul_left_comm,
        ← RCLike.ofReal_mul, ← Real.rpow_add hpos]
      have hexp : (p / q - 1) + (1 - p / q) = 0 := by ring
      rw [hexp, Real.rpow_zero, RCLike.ofReal_one, mul_one]
  let q' : ℝ := q / (q - 1)
  have hq'_pos : 0 < q' := lt_of_lt_of_le zero_lt_one (rpow_conj_ge_one hq1)
  have hy' : ∃ C' : ℝ≥0, IsWeakDualLp 𝕜 q y' C' := by
    rcases eq_or_lt_of_le hp1 with rfl | hp_gt
    · rw [IsWeakDualLp] at hy
      simp only [↓reduceIte] at hy
      simp only [Real.rpow_one] at ha
      have ha_nn : Summable fun i ↦ ‖a i‖₊ := by simpa [← NNReal.summable_coe] using ha
      let S₁ : ℝ≥0 := ∑' i : ℕ, ‖a i‖₊
      refine ⟨(S₁ ^ (1 / q')) * C, ?_⟩
      rw [IsWeakDualLp]
      simp only [hq1.ne', ↓reduceIte]
      intro b hb
      have hexp : (1 - 1 / q) * q' = 1 := by
        dsimp [q']
        have hqsub : q - 1 ≠ 0 := sub_ne_zero.mpr hq1.ne'
        field_simp [hq0, hqsub]
      have hterm_b : ∀ i : ℕ, ‖b (y' i)‖ ^ q' ≤ ‖a i‖ * (C : ℝ) ^ q' := fun i ↦ by
        by_cases hai : a i = 0
        · simp [y', r, hai, Real.zero_rpow hq'_pos.ne']
        · have hpos : 0 < ‖a i‖ := norm_pos_iff.mpr hai
          dsimp [y', r]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hai, map_smul, norm_smul, RCLike.norm_ofReal,
            abs_of_nonneg (Real.rpow_nonneg hpos.le _), Real.mul_rpow
            (Real.rpow_nonneg hpos.le _) (norm_nonneg _), ← Real.rpow_mul hpos.le, hexp,
            Real.rpow_one]
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) ?_ hq'_pos.le)
            hpos.le
          exact (b.le_opNorm (y i)).trans ((mul_le_of_le_one_left (norm_nonneg _) hb).trans (hy i))
      have hs : Summable fun i ↦ ‖b (y' i)‖ ^ q' :=
        Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_b (ha.mul_right ((C : ℝ) ^ q'))
      refine ⟨hs, (hs.tsum_le_tsum hterm_b (ha.mul_right ((C : ℝ) ^ q'))).trans_eq ?_⟩
      rw [tsum_mul_right, NNReal.coe_mul, NNReal.coe_rpow,
        Real.mul_rpow (Real.rpow_nonneg (NNReal.coe_nonneg _) _) C.coe_nonneg,
        ← Real.rpow_mul (NNReal.coe_nonneg _), one_div_mul_cancel hq'_pos.ne', Real.rpow_one]
      have hS₁ : (S₁ : ℝ) = ∑' i : ℕ, ‖a i‖ := by
        dsimp [S₁]
        rw [NNReal.coe_tsum]
        rfl
      rw [hS₁]
    · rw [IsWeakDualLp] at hy
      simp only [hp_gt.ne', ↓reduceIte] at hy
      let p' : ℝ := p / (p - 1)
      let u : ℝ := p * (q - 1) / (q - p)
      let v : ℝ := p * (q - 1) / (q * (p - 1))
      have hp_sub : 0 < p - 1 := sub_pos.mpr hp_gt
      have hq_sub : 0 < q - 1 := sub_pos.mpr hq1
      have hqp_pos : 0 < q - p := sub_pos.mpr hlt
      have huv_conj : u.HolderConjugate v := by
        rw [Real.holderConjugate_iff]
        refine ⟨?_, ?_⟩
        · dsimp [u]
          rw [one_lt_div hqp_pos]
          nlinarith
        · dsimp [u, v]
          have hp0 : p ≠ 0 := by linarith
          field_simp [hp0, hq_sub.ne', hp_sub.ne', hqp_pos.ne']
          ring
      have hexp_u : (1 - p / q) * q' * u = p := by
        dsimp [q', u]
        field_simp [hq0, hq_sub.ne', hqp_pos.ne']
      have hexp_v : q' * v = p' := by
        dsimp [q', p', v]
        field_simp [hq0, hq_sub.ne', hp_sub.ne']
      let S_p : ℝ≥0 := ∑' i : ℕ, ‖a i‖₊ ^ p
      refine ⟨(S_p ^ (1 / u)) ^ (1 / q') * C, ?_⟩
      rw [IsWeakDualLp]
      simp only [hq1.ne', ↓reduceIte]
      intro b hb
      obtain ⟨hs_b, hsum_b⟩ := hy b hb
      let f : ℕ → ℝ≥0 := fun i ↦ ‖a i‖₊ ^ ((1 - p / q) * q')
      let g : ℕ → ℝ≥0 := fun i ↦ ‖b (y i)‖₊ ^ q'
      have hf_sum : Summable fun i ↦ f i ^ u := by
        have heq : (fun i : ℕ ↦ ((f i ^ u : ℝ≥0) : ℝ)) = fun i ↦ ‖a i‖ ^ p := by
          ext i
          dsimp [f]
          rw [← Real.rpow_mul (norm_nonneg _), hexp_u]
        rw [← NNReal.summable_coe, heq]
        exact ha
      have hg_sum : Summable fun i ↦ g i ^ v := by
        have heq : (fun i : ℕ ↦ ((g i ^ v : ℝ≥0) : ℝ)) = fun i ↦ ‖b (y i)‖ ^ p' := by
          ext i
          dsimp [g]
          rw [← Real.rpow_mul (norm_nonneg _), hexp_v]
        rw [← NNReal.summable_coe, heq]
        exact hs_b
      obtain ⟨hfg_sum, hfg_le⟩ := NNReal.summable_and_inner_le_Lp_mul_Lq_tsum huv_conj hf_sum hg_sum
      have hterm_eq : ∀ i : ℕ, ‖b (y' i)‖ ^ q' ≤ ((f i * g i : ℝ≥0) : ℝ) := fun i ↦ by
        by_cases hai : a i = 0
        · have h0 : ‖b (y' i)‖ ^ q' = 0 := by simp [y', r, hai, Real.zero_rpow hq'_pos.ne']
          exact h0.symm ▸ NNReal.coe_nonneg (f i * g i)
        · have hpos : 0 < ‖a i‖ := norm_pos_iff.mpr hai
          dsimp [y', r, f, g]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hai, map_smul, norm_smul, RCLike.norm_ofReal,
            abs_of_nonneg (Real.rpow_nonneg hpos.le _),
            Real.mul_rpow (Real.rpow_nonneg hpos.le _) (norm_nonneg _),
            ← Real.rpow_mul hpos.le]
      have hs : Summable fun i ↦ ‖b (y' i)‖ ^ q' :=
        Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_eq (NNReal.summable_coe.mpr hfg_sum)
      refine ⟨hs, (hs.tsum_le_tsum hterm_eq (NNReal.summable_coe.mpr hfg_sum)).trans ?_⟩
      have hfg_coe : ∑' i : ℕ, ((f i * g i : ℝ≥0) : ℝ) ≤
          ((S_p : ℝ) ^ (1 / u)) * (((C : ℝ) ^ p') ^ (1 / v)) := by
        have h1 : ((∑' i : ℕ, f i * g i : ℝ≥0) : ℝ) ≤
            (((∑' i, f i ^ u) ^ (1 / u) * (∑' i, g i ^ v) ^ (1 / v) : ℝ≥0) : ℝ) :=
          NNReal.coe_le_coe.mpr hfg_le
        rw [NNReal.coe_tsum] at h1
        refine h1.trans ?_
        rw [NNReal.coe_mul, NNReal.coe_rpow]
        have hf_eq : ((∑' i : ℕ, f i ^ u : ℝ≥0) : ℝ) = (S_p : ℝ) := by
          rw [NNReal.coe_tsum, NNReal.coe_tsum]
          refine tsum_congr fun i ↦ ?_
          dsimp [f]
          rw [← Real.rpow_mul (norm_nonneg _), hexp_u]
        have hg_le : ((∑' i : ℕ, g i ^ v : ℝ≥0) : ℝ) ≤ (C : ℝ) ^ p' := by
          rw [NNReal.coe_tsum]
          have hcon : (∑' i : ℕ, ((g i ^ v : ℝ≥0) : ℝ)) = ∑' i : ℕ, ‖b (y i)‖ ^ p' := by
            refine tsum_congr fun i ↦ ?_
            dsimp [g]
            rw [← Real.rpow_mul (norm_nonneg _), hexp_v]
          rw [hcon]
          exact hsum_b
        rw [hf_eq]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (NNReal.coe_nonneg _) hg_le
          (by dsimp [v]; positivity)) (Real.rpow_nonneg (NNReal.coe_nonneg _) _)
      refine hfg_coe.trans_eq ?_
      rw [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_rpow,
        Real.mul_rpow (by positivity) C.coe_nonneg,
        ← Real.rpow_mul C.coe_nonneg,
        ← Real.rpow_mul (by positivity),
        show q / (q - 1) = q' from rfl,
        one_div_mul_cancel hq'_pos.ne', Real.rpow_one]
      have hv_eq : p' * (1 / v) = q' := by
        dsimp [p', q', v]
        field_simp [hq0, hq_sub.ne', hp_sub.ne']
      rw [hv_eq]
  obtain ⟨C', hC'⟩ := hy'
  refine ⟨a', y', C', ha', hC', fun x ↦ ?_⟩
  simpa only [hterm x] using hsum x

/-- Generalized approximation scheme `Q_0 = {{0}}`, `Q_{n+1} = {V ≤ N_{n+1}(E)}` of `n`-nuclear
operators on `E →L[𝕜] E` (`main.tex:348`). -/
noncomputable def pNuclearScheme (𝕜 : Type*) [RCLike 𝕜] (E : Type*) [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] : GeneralizedApproximationScheme 𝕜 (E →L[𝕜] E) :=
  let S : ℕ → Submodule 𝕜 (E →L[𝕜] E) := fun
    | 0 => ⊥
    | n + 1 => pNuclearSubmodule 𝕜 E E (by exact_mod_cast Nat.succ_pos n : 1 ≤ ((n + 1 : ℕ) : ℝ))
  GeneralizedApproximationScheme.ofSubmoduleSeq S rfl <| monotone_nat_of_le_succ fun
    | 0 => bot_le
    | n + 1 => fun T hT ↦ isPNuclear_mono (by exact_mod_cast Nat.succ_pos n)
        (by push_cast; linarith) hT

/-- Stability and nuclearity conditions for an exponent sequence `a : ℕ → ℝ` (`main.tex:349`). -/
structure IsStableNuclearExponentSeq (a : ℕ → ℝ) : Prop where
  /-- Positivity normalization `1 ≤ a n`. -/
  one_le : ∀ n : ℕ, 1 ≤ a n
  /-- Non-decreasing condition. -/
  mono : Monotone a
  /-- Grothendieck--Pietsch nuclearity condition `∑ R ^ (-a n) < ∞` for some `R > 1`. -/
  nuclear : ∃ R : ℝ, 1 < R ∧ Summable fun n : ℕ ↦ R ^ (-a n)
  /-- Stability `a (2 * n + 1) ≤ C * a n`. -/
  stable : ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, a (2 * n + 1) ≤ C * a n

/-- Joint non-vacuity witness for `IsStableNuclearExponentSeq`: `a n = n + 1`. -/
theorem isStableNuclearExponentSeq_natSucc :
    IsStableNuclearExponentSeq (fun n : ℕ ↦ (n : ℝ) + 1) where
  one_le n := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  mono m n hmn := by dsimp; gcongr
  nuclear := ⟨2, by norm_num, by
    have heq : (fun n : ℕ ↦ (2 : ℝ) ^ (-((n : ℝ) + 1))) =
        fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
      ext n
      rw [← Real.rpow_natCast (1 / 2 : ℝ) n, neg_add, Real.rpow_add two_pos]
      simp [Real.rpow_neg zero_le_two, one_div]
      ring
    rw [heq]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _⟩
  stable := ⟨2, by norm_num, fun n ↦ by push_cast; linarith⟩

/-- An operator `T : E →L[𝕜] F` is `Λ_∞(α)`-nuclear (Dubinsky--Ramanujan 1972) if
`T x = ∑' n, ξ n • a n x • y n` with `‖a n‖, ‖y n‖ ≤ 1` and `∑ ‖ξ n‖ R^{α n} < ∞` for every
`R > 1`. -/
def IsPowerSeriesNuclear (𝕜 : Type*) [RCLike 𝕜] {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] (α : ℕ → ℝ) (T : E →L[𝕜] F) :
    Prop :=
  ∃ (ξ : ℕ → 𝕜) (a : ℕ → StrongDual 𝕜 E) (y : ℕ → F),
    (∀ R : ℝ, 1 < R → Summable fun n : ℕ ↦ ‖ξ n‖ * R ^ α n) ∧
      (∀ n : ℕ, ‖a n‖ ≤ 1) ∧ (∀ n : ℕ, ‖y n‖ ≤ 1) ∧
      ∀ x : E, HasSum (fun n : ℕ ↦ ξ n • a n x • y n) (T x)

private lemma summable_interleave_rpow_of_stable {𝕜 : Type*} [RCLike 𝕜] {α : ℕ → ℝ}
    (hαmono : Monotone α) (hstab : ∃ C : ℝ, 1 ≤ C ∧ ∀ n, α (2 * n + 1) ≤ C * α n)
    {ξ₁ ξ₂ : ℕ → 𝕜}
    (hξ₁ : ∀ R : ℝ, 1 < R → Summable fun n ↦ ‖ξ₁ n‖ * R ^ α n)
    (hξ₂ : ∀ R : ℝ, 1 < R → Summable fun n ↦ ‖ξ₂ n‖ * R ^ α n) :
    ∀ R : ℝ, 1 < R → Summable fun k ↦ ‖interleave ξ₁ ξ₂ k‖ * R ^ α k := by
  rcases hstab with ⟨C, hC1, hC⟩
  intro R hR
  have hR0 : 0 ≤ R := zero_le_one.trans hR.le
  have hRK : 1 < R ^ C := Real.one_lt_rpow hR (by linarith)
  have hbd_even : ∀ n : ℕ, ‖ξ₁ n‖ * R ^ α (2 * n) ≤ ‖ξ₁ n‖ * (R ^ C) ^ α n := fun n ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [← Real.rpow_mul hR0]
    exact Real.rpow_le_rpow_of_exponent_le hR.le ((hαmono (Nat.le_succ (2 * n))).trans (hC n))
  have hbd_odd : ∀ n : ℕ, ‖ξ₂ n‖ * R ^ α (2 * n + 1) ≤ ‖ξ₂ n‖ * (R ^ C) ^ α n := fun n ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [← Real.rpow_mul hR0]
    exact Real.rpow_le_rpow_of_exponent_le hR.le (hC n)
  have hle : ∀ k : ℕ, ‖interleave ξ₁ ξ₂ k‖ * R ^ α k ≤
      interleave (fun n ↦ ‖ξ₁ n‖ * (R ^ C) ^ α n) (fun n ↦ ‖ξ₂ n‖ * (R ^ C) ^ α n) k := fun k ↦ by
    rcases Nat.even_or_odd k with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · rw [show n + n = 2 * n by omega]
      have hk : (2 * n) % 2 = 0 := by omega
      have hdiv : (2 * n) / 2 = n := by omega
      dsimp [interleave]
      simp only [hk, hdiv, ↓reduceIte]
      exact hbd_even n
    · have hk : (2 * n + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * n + 1) / 2 = n := by omega
      dsimp [interleave]
      simp only [hk, hdiv, ↓reduceIte]
      exact hbd_odd n
  exact Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hR0 _))
    hle (summable_interleave (hξ₁ (R ^ C) hRK) (hξ₂ (R ^ C) hRK))

/-- The `𝕜`-submodule of `Λ_∞(α)`-nuclear operators in `E →L[𝕜] F` for a stable
non-decreasing exponent sequence `α`. -/
def powerSeriesNuclearSubmodule (𝕜 : Type*) [RCLike 𝕜] (E F : Type*) [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] (α : ℕ → ℝ)
    (hαmono : Monotone α) (hstab : ∃ C : ℝ, 1 ≤ C ∧ ∀ n, α (2 * n + 1) ≤ C * α n) :
    Submodule 𝕜 (E →L[𝕜] F) where
  carrier := {T : E →L[𝕜] F | IsPowerSeriesNuclear 𝕜 α T}
  zero_mem' := ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ _ ↦ by simp, fun _ ↦ by simp,
    fun _ ↦ by simp, fun _ ↦ by simp⟩
  add_mem' := by
    rintro S T ⟨ξ₁, a₁, y₁, hξ₁, ha₁, hy₁, hS⟩ ⟨ξ₂, a₂, y₂, hξ₂, ha₂, hy₂, hT⟩
    refine ⟨interleave ξ₁ ξ₂, interleave a₁ a₂, interleave y₁ y₂,
      summable_interleave_rpow_of_stable hαmono hstab hξ₁ hξ₂, fun k ↦ ?_, fun k ↦ ?_,
      fun x ↦ ?_⟩
    · dsimp [interleave]; split_ifs <;> [exact ha₁ _; exact ha₂ _]
    · dsimp [interleave]; split_ifs <;> [exact hy₁ _; exact hy₂ _]
    · have heq : (fun k ↦ interleave ξ₁ ξ₂ k • interleave a₁ a₂ k x • interleave y₁ y₂ k) =
          interleave (fun i ↦ ξ₁ i • a₁ i x • y₁ i) (fun i ↦ ξ₂ i • a₂ i x • y₂ i) := by
        ext k
        dsimp [interleave]
        split_ifs <;> rfl
      rw [heq]
      exact hasSum_interleave (hS x) (hT x)
  smul_mem' := by
    rintro c T ⟨ξ, a, y, hξ, ha, hy, hT⟩
    refine ⟨fun n ↦ c * ξ n, a, y, fun R hR ↦ ?_, ha, hy, fun x ↦ ?_⟩
    · have heq : (fun n ↦ ‖c * ξ n‖ * R ^ α n) = fun n ↦ ‖c‖ * (‖ξ n‖ * R ^ α n) := by
        ext n; rw [norm_mul, mul_assoc]
      rw [heq]
      exact (hξ R hR).mul_left _
    · have heq : (fun n ↦ (c * ξ n) • a n x • y n) = fun n ↦ c • (ξ n • a n x • y n) := by
        ext n; rw [mul_smul]
      rw [heq]
      exact (hT x).const_smul c

/-- Generalized approximation scheme `Q_0 = {{0}}`, `Q_k = {V ≤ Λ_∞(a^k)-nuclear(E)}`
where `a^k = (a_n)^{1 + 1/k}` for a stable nuclear exponent sequence `a` (`main.tex:349-350`). -/
noncomputable def powerSeriesNuclearScheme (𝕜 : Type*) [RCLike 𝕜] (E : Type*)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (a : ℕ → ℝ) (ha : IsStableNuclearExponentSeq a) :
    GeneralizedApproximationScheme 𝕜 (E →L[𝕜] E) :=
  let α : ℕ → ℕ → ℝ := fun k n ↦ a n ^ (1 + 1 / ((k : ℝ) + 1))
  let S : ℕ → Submodule 𝕜 (E →L[𝕜] E) := fun
    | 0 => ⊥
    | k + 1 => powerSeriesNuclearSubmodule 𝕜 E E (α k)
        (fun m n hmn ↦ Real.rpow_le_rpow (zero_le_one.trans (ha.one_le m)) (ha.mono hmn)
          (by positivity))
        (by
          rcases ha.stable with ⟨C, hC1, hC⟩
          let r : ℝ := 1 + 1 / ((k : ℝ) + 1)
          refine ⟨C ^ r, Real.one_le_rpow hC1 (by positivity), fun n ↦ ?_⟩
          have hr : 0 ≤ r := by positivity
          calc a (2 * n + 1) ^ r ≤ (C * a n) ^ r :=
                Real.rpow_le_rpow (zero_le_one.trans (ha.one_le _)) (hC n) hr
            _ = C ^ r * a n ^ r := Real.mul_rpow (zero_le_one.trans hC1)
                (zero_le_one.trans (ha.one_le n)))
  GeneralizedApproximationScheme.ofSubmoduleSeq S rfl <| monotone_nat_of_le_succ fun
    | 0 => bot_le
    | k + 1 => by
      rintro T ⟨ξ, f, y, hξ, hf, hy, hsum⟩
      refine ⟨ξ, f, y, fun R hR ↦ ?_, hf, hy, hsum⟩
      have hR0 : 0 ≤ R := zero_le_one.trans hR.le
      refine (hξ R hR).of_nonneg_of_le (fun n ↦ mul_nonneg (norm_nonneg _)
        (Real.rpow_nonneg hR0 _)) fun n ↦ ?_
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR.le ?_)
        (norm_nonneg _)
      refine Real.rpow_le_rpow_of_exponent_le (ha.one_le n) ?_
      have hk1 : 0 < (k : ℝ) + 1 := by positivity
      gcongr
      linarith

end NuclearSchemes

end Papers.arxiv_2306_03629
