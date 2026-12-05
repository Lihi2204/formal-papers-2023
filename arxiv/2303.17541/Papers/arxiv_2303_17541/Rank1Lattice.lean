module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Bartel, Fabian Taubert, "Nonlinear
   Approximation with Subsampled Rank-1 Lattices", arXiv:2303.17541v2,
   https://arxiv.org/abs/2303.17541v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_17541/README.md.
-/

public import Papers.arxiv_2303_17541.Defs

/-!
# Rank-1 Lattices, Reconstructing Property, and Least-Squares Approximation

Defines rank-1 lattice points, difference sets, the reconstructing property on difference sets,
sampling Fourier matrices, discrete least-squares trigonometric polynomial approximation
$S_{\bm X} f$, approximated projected Fourier coefficients, and the deterministic least-squares
error splitting bound.

## Main declarations

- `Papers.arxiv_2303_17541.rank1LatticePoint`, `Papers.arxiv_2303_17541.diffSet`, and
  `Papers.arxiv_2303_17541.IsReconstructingOn`: rank-1 lattice points and the reconstructing
  property on difference sets.
- `Papers.arxiv_2303_17541.isReconstructingOn_rank1LatticePoint_iff` and
  `Papers.arxiv_2303_17541.isReconstructingOn_iff_mz_eq_one`: lattice divisibility
  characterization of the reconstructing property and equivalence with the `A = B = 1`
  Marcinkiewicz–Zygmund identity.
- `Papers.arxiv_2303_17541.IsReconstructingOn.average_norm_sq_fourierProj_sub`: exact quadrature
  of `‖P_{I_M} f - P_I f‖^2` on a reconstructing point set.
- `Papers.arxiv_2303_17541.fourierMatrix`, `Papers.arxiv_2303_17541.lsqFourierCoeff`,
  `Papers.arxiv_2303_17541.lsqTrigApprox`, and
  `Papers.arxiv_2303_17541.lsqTrigApprox_minimizes`: discrete least-squares trigonometric
  polynomial approximation and its variational optimality.
- `Papers.arxiv_2303_17541.l2NormSq_sub_trigPoly`,
  `Papers.arxiv_2303_17541.l2NormSq_lsqTrigApprox_le_of_loewner`, and
  `Papers.arxiv_2303_17541.l2NormSq_sub_lsqTrigApprox_le`: Pythagorean trigonometric
  approximation identity, stability, and error splitting under `(n / 2) • 1 ≤ Lᴴ * L`.
- `Papers.arxiv_2303_17541.approxProjFourierCoeff`: approximated projected Fourier coefficients.

## Source correspondence

- `paper_expand.tex` (`arXiv:2303.17541v2`): Section 2.2
  (`eq:recon`, least-squares operator $S_{\bm X}$), Section 3 (`eq:apprproj`), Appendix A
  (`eq:lkjfs`).

## Formalization notes

None.
-/

public section

noncomputable section

open scoped ComplexConjugate BigOperators Matrix MatrixOrder ComplexOrder ENNReal

open MeasureTheory Finset

namespace Papers.arxiv_2303_17541

section Rank1LatticesAndLeastSquares

variable {d : ℕ}

/-- Local Haar measure space on `UnitAddCircle`. -/
local instance instMeasureSpaceUnitAddCircleRL : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

local instance instIsProbabilityMeasureUnitAddCircleRL :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

local instance instIsProbabilityMeasureTorusVolumeRL (d : ℕ) :
    IsProbabilityMeasure (torusVolume d) :=
  Measure.pi.instIsProbabilityMeasure _

private lemma continuousMap_memLp_rl (g : C(UnitAddTorus (Fin d), ℂ)) :
    MemLp (fun x ↦ g x) 2 (torusVolume d) :=
  g.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma memLp_integrable_norm_sq_rl {g : UnitAddTorus (Fin d) → ℂ}
    (hg : MemLp g 2 (torusVolume d)) :
    Integrable (fun x ↦ ‖g x‖ ^ 2) (torusVolume d) := by
  have hmul : Integrable ((fun x ↦ ‖g x‖) * (fun x ↦ ‖g x‖)) (torusVolume d) :=
    hg.norm.integrable_mul hg.norm
  have heq : ((fun x ↦ ‖g x‖) * (fun x ↦ ‖g x‖)) = fun x ↦ ‖g x‖ ^ 2 := by
    ext x; simp [sq]
  rwa [heq] at hmul

/-- The $i$-th point of a rank-1 lattice of size $M$ with generating vector `z : Fin d → ℝ` on the
$d$-dimensional unit torus $\mathbb{T}^d$. -/
def rank1LatticePoint (M : ℕ) (z : Fin d → ℝ) (i : Fin M) : UnitAddTorus (Fin d) :=
  fun j ↦ ((i.val : ℝ) * z j / (M : ℝ) : UnitAddCircle)

lemma rank1LatticePoint_def (M : ℕ) (z : Fin d → ℝ) (i : Fin M) :
    rank1LatticePoint M z i = fun j ↦ ((i.val : ℝ) * z j / (M : ℝ) : UnitAddCircle) := by
  unfold rank1LatticePoint; rfl

/-- Difference set `\mathcal{D}(I) = \{k - l : k, l \in I\}` of a finite frequency set `I`. -/
def diffSet (I : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) :=
  (I ×ˢ I).image fun p ↦ p.1 - p.2

lemma mem_diffSet_iff {I : Finset (Fin d → ℤ)} {m : Fin d → ℤ} :
    m ∈ diffSet I ↔ ∃ k ∈ I, ∃ l ∈ I, k - l = m := by
  simp [diffSet, and_assoc]

lemma sub_mem_diffSet {I : Finset (Fin d → ℤ)} {k l : Fin d → ℤ} (hk : k ∈ I) (hl : l ∈ I) :
    k - l ∈ diffSet I :=
  mem_diffSet_iff.mpr ⟨k, hk, l, hl, rfl⟩

/-- Reconstructing property (eq. 176): a point set `X : Fin M → UnitAddTorus (Fin d)` integrates
all difference frequencies `m ∈ diffSet I` exactly. -/
def IsReconstructingOn {M : ℕ} (X : Fin M → UnitAddTorus (Fin d))
    (I : Finset (Fin d → ℤ)) : Prop :=
  ∀ m ∈ diffSet I, ((M : ℂ)⁻¹) * ∑ i : Fin M, UnitAddTorus.mFourier m (X i) =
    if m = 0 then 1 else 0

lemma isReconstructingOn_def {M : ℕ} (X : Fin M → UnitAddTorus (Fin d))
    (I : Finset (Fin d → ℤ)) :
    IsReconstructingOn X I =
      (∀ m ∈ diffSet I, ((M : ℂ)⁻¹) * ∑ i : Fin M, UnitAddTorus.mFourier m (X i) =
        if m = 0 then 1 else 0) := by
  unfold IsReconstructingOn; rfl

/-- Exact quadrature of `‖P_{I_M} f - P_I f‖^2` on a reconstructing point set for `I_M`
(`I ⊆ I_M`). -/
theorem IsReconstructingOn.average_norm_sq_fourierProj_sub {M : ℕ}
    {X : Fin M → UnitAddTorus (Fin d)} {I I_M : Finset (Fin d → ℤ)}
    (hrec : IsReconstructingOn X I_M) (hsub : I ⊆ I_M)
    (f : UnitAddTorus (Fin d) → ℂ) :
    ((M : ℝ)⁻¹) * ∑ i : Fin M, ‖fourierProj I_M f (X i) - fourierProj I f (X i)‖ ^ 2 =
      l2NormSq (fun x ↦ fourierProj I_M f x - fourierProj I f x) := by
  classical
  have hcast : (((((M : ℝ)⁻¹) *
      ∑ i : Fin M, ‖fourierProj I_M f (X i) - fourierProj I f (X i)‖ ^ 2 : ℝ)) : ℂ) =
      (l2NormSq (fun x ↦ fourierProj I_M f x - fourierProj I f x) : ℂ) := by
    rw [l2NormSq_fourierProj_sub_fourierProj hsub f]
    push_cast
    have hterm : ∀ i : Fin M,
        ((‖fourierProj I_M f (X i) - fourierProj I f (X i)‖ : ℂ) ^ 2) =
          ∑ k ∈ I_M \ I, ∑ l ∈ I_M \ I,
            conj (UnitAddTorus.mFourierCoeff f k) * UnitAddTorus.mFourierCoeff f l *
              UnitAddTorus.mFourier (l - k) (X i) := by
      intro i
      have hdiff : fourierProj I_M f (X i) - fourierProj I f (X i) =
          ∑ k ∈ I_M \ I, UnitAddTorus.mFourierCoeff f k * UnitAddTorus.mFourier k (X i) := by
        simp only [fourierProj_apply]
        exact (Finset.sum_sdiff_eq_sub
          (f := fun k ↦ UnitAddTorus.mFourierCoeff f k * UnitAddTorus.mFourier k (X i)) hsub).symm
      rw [hdiff]
      set s : ℂ := ∑ k ∈ I_M \ I, UnitAddTorus.mFourierCoeff f k * UnitAddTorus.mFourier k (X i)
      have hsq : ((‖s‖ : ℂ) ^ 2) = conj s * s :=
        (Complex.conj_mul' s).symm
      rw [hsq]
      simp only [s, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_mul, ← UnitAddTorus.mFourier_neg]
      have hsub_eq : -k + l = l - k := neg_add_eq_sub k l
      have hmul : UnitAddTorus.mFourier (-k) (X i) * UnitAddTorus.mFourier l (X i) =
          UnitAddTorus.mFourier (l - k) (X i) := by
        rw [← UnitAddTorus.mFourier_add, hsub_eq]
      rw [← hmul]
      ring
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := I_M \ I), ← Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkM : k ∈ I_M := (Finset.mem_sdiff.mp hk).1
    have hinner : ∀ l ∈ I_M \ I,
        ((M : ℂ)⁻¹) * (conj (UnitAddTorus.mFourierCoeff f k) * UnitAddTorus.mFourierCoeff f l *
          ∑ i : Fin M, UnitAddTorus.mFourier (l - k) (X i)) =
          if l = k then ((‖UnitAddTorus.mFourierCoeff f k‖ : ℂ) ^ 2) else 0 := by
      intro l hl
      have hlM : l ∈ I_M := (Finset.mem_sdiff.mp hl).1
      have hquad := hrec (l - k) (sub_mem_diffSet hlM hkM)
      simp only [sub_eq_zero] at hquad
      have hmul : ((M : ℂ)⁻¹) * (conj (UnitAddTorus.mFourierCoeff f k) *
          UnitAddTorus.mFourierCoeff f l * ∑ i : Fin M, UnitAddTorus.mFourier (l - k) (X i)) =
          conj (UnitAddTorus.mFourierCoeff f k) * UnitAddTorus.mFourierCoeff f l *
            (((M : ℂ)⁻¹) * ∑ i : Fin M, UnitAddTorus.mFourier (l - k) (X i)) := by ring
      rw [hmul, hquad]
      split_ifs with hlk
      · rw [hlk, mul_one, Complex.conj_mul']
      · simp
    simp_rw [← Finset.mul_sum]
    rw [Finset.mul_sum, Finset.sum_congr rfl hinner, Finset.sum_ite_eq',
      ite_eq_left_of_eq_true _ _ (eq_true hk)]
  exact Complex.ofReal_injective hcast

/-- Lattice divisibility characterization of the reconstructing property (`eq:recon`). -/
theorem isReconstructingOn_rank1LatticePoint_iff {M : ℕ} (hM : 0 < M)
    (z : Fin d → ℤ) (I : Finset (Fin d → ℤ)) :
    IsReconstructingOn (rank1LatticePoint M fun j ↦ (z j : ℝ)) I ↔
      ∀ m ∈ diffSet I, (M : ℤ) ∣ (∑ j : Fin d, m j * z j) → m = 0 := by
  rw [isReconstructingOn_def]
  refine forall₂_congr fun m _ ↦ ?_
  set s : ℤ := ∑ j : Fin d, m j * z j
  let ω : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I * (s : ℂ) / (M : ℂ))
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hpi_ne : (2 : ℂ) * ↑Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero]
  have hω_pow : ∀ i : Fin M,
      UnitAddTorus.mFourier m (rank1LatticePoint M (fun j ↦ (z j : ℝ)) i) = ω ^ i.val := fun i ↦ by
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, rank1LatticePoint_def]
    simp_rw [fourier_coe_apply (T := (1 : ℝ))]
    rw [← Complex.exp_sum, ← Complex.exp_nat_mul]
    congr 1; simp only [s]; push_cast
    rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hdvd_iff : ω = 1 ↔ (M : ℤ) ∣ s := by
    rw [Complex.exp_eq_one_iff]
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
    · have hk' : (s : ℂ) = (M : ℂ) * (k : ℂ) := ((div_eq_iff hM_ne).mp <| by
        calc (s : ℂ) / (M : ℂ)
            = (2 * ↑Real.pi * Complex.I * (s : ℂ) / (M : ℂ)) /
                (2 * ↑Real.pi * Complex.I) := by field_simp [hpi_ne]
          _ = ((k : ℂ) * (2 * ↑Real.pi * Complex.I)) /
                (2 * ↑Real.pi * Complex.I) := by rw [hk]
          _ = (k : ℂ) := by field_simp [hpi_ne]).trans (mul_comm _ _)
      exact_mod_cast hk'
    · have hk' : (s : ℂ) = (M : ℂ) * (k : ℂ) := by exact_mod_cast hk
      rw [hk']; field_simp [hM_ne]
  simp_rw [hω_pow, Fin.sum_univ_eq_sum_range (fun i ↦ ω ^ i) M]
  by_cases hω1 : ω = 1
  · have hdvd : (M : ℤ) ∣ s := hdvd_iff.mp hω1
    by_cases hm : m = 0 <;> simp [hω1, hdvd, hm, hM_ne]
  · have hdvd : ¬ (M : ℤ) ∣ s := fun h ↦ hω1 (hdvd_iff.mpr h)
    have hm : m ≠ 0 := fun hm0 ↦ hdvd (by simp [s, hm0])
    have hωM : ω ^ M = 1 := by
      rw [← Complex.exp_nat_mul]
      have hexp : (M : ℂ) * (2 * ↑Real.pi * Complex.I * (s : ℂ) / (M : ℂ)) =
          (s : ℂ) * (2 * ↑Real.pi * Complex.I) := by field_simp [hM_ne]
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    simp [hdvd, hm, geom_sum_eq hω1 M, hωM]

private lemma mz_pair_eq_zero {M : ℕ} (hM : 0 < M)
    {X : Fin M → UnitAddTorus (Fin d)} {I : Finset (Fin d → ℤ)}
    (hmz : ∀ c : I → ℂ, ((M : ℝ)⁻¹) *
      ∑ r : Fin M, ‖∑ k : I, c k * UnitAddTorus.mFourier k.1 (X r)‖ ^ 2 =
      ∑ k : I, ‖c k‖ ^ 2)
    {k l : I} (hkl : k ≠ l) {w : ℂ} (hw : ‖w‖ = 1) :
    w * (((M : ℂ)⁻¹) * ∑ r : Fin M, UnitAddTorus.mFourier (l.1 - k.1) (X r)) +
      conj w * conj (((M : ℂ)⁻¹) *
        ∑ r : Fin M, UnitAddTorus.mFourier (l.1 - k.1) (X r)) = 0 := by
  classical
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  let c : I → ℂ := fun i ↦ if i = k then 1 else if i = l then w else 0
  have hrhs : ∑ i : I, ‖c i‖ ^ 2 = 2 := by
    have ht : ∀ i : I, ‖c i‖ ^ 2 = (if i = k then (1 : ℝ) else 0) + (if i = l then 1 else 0) :=
      fun i ↦ by by_cases hik : i = k <;> by_cases hil : i = l <;> simp_all [c]
    simp_rw [ht, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num
  have hsum : ∀ r : Fin M, (∑ i : I, c i * UnitAddTorus.mFourier i.1 (X r)) =
      UnitAddTorus.mFourier k.1 (X r) + w * UnitAddTorus.mFourier l.1 (X r) := fun r ↦ by
    have ht : ∀ i : I, c i * UnitAddTorus.mFourier i.1 (X r) =
        (if i = k then UnitAddTorus.mFourier k.1 (X r) else 0) +
          (if i = l then w * UnitAddTorus.mFourier l.1 (X r) else 0) :=
      fun i ↦ by by_cases hik : i = k <;> by_cases hil : i = l <;> simp_all [c]
    simp_rw [ht, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hexp : ∀ r : Fin M,
      ((‖UnitAddTorus.mFourier k.1 (X r) + w * UnitAddTorus.mFourier l.1 (X r)‖ : ℂ) ^ 2) =
        2 + (w * UnitAddTorus.mFourier (l.1 - k.1) (X r) +
          conj w * conj (UnitAddTorus.mFourier (l.1 - k.1) (X r))) := fun r ↦ by
    have hmul : ∀ p q : Fin d → ℤ,
        conj (UnitAddTorus.mFourier p (X r)) * UnitAddTorus.mFourier q (X r) =
          UnitAddTorus.mFourier (q - p) (X r) := fun p q ↦ by
      rw [← UnitAddTorus.mFourier_neg, ← UnitAddTorus.mFourier_add, neg_add_eq_sub]
    have hba : conj (UnitAddTorus.mFourier l.1 (X r)) * UnitAddTorus.mFourier k.1 (X r) =
        conj (UnitAddTorus.mFourier (l.1 - k.1) (X r)) := by
      rw [← hmul k.1 l.1, map_mul, starRingEnd_self_apply, mul_comm]
    have hww : conj w * w = 1 := by rw [Complex.conj_mul', hw]; norm_num
    have hself : ∀ p : Fin d → ℤ,
        conj (UnitAddTorus.mFourier p (X r)) * UnitAddTorus.mFourier p (X r) = 1 := fun p ↦ by
      rw [hmul, sub_self, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply]
    rw [(Complex.conj_mul' _).symm]
    simp only [map_add, map_mul]
    linear_combination hself k.1 + (conj w * w) * hself l.1 + hww + w * hmul k.1 l.1 + conj w * hba
  have hspec : ((((M : ℝ)⁻¹) *
      ∑ r : Fin M, ‖∑ i : I, c i * UnitAddTorus.mFourier i.1 (X r)‖ ^ 2 : ℝ) : ℂ) =
      ((∑ i : I, ‖c i‖ ^ 2 : ℝ) : ℂ) := congr_arg Complex.ofReal (hmz c)
  simp_rw [hsum] at hspec; rw [hrhs] at hspec; push_cast at hspec
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_add, ← Finset.mul_sum] at hspec
  have hM2 : ((M : ℂ)⁻¹) * ((M : ℂ) * 2) = 2 := by field_simp [hM_ne]
  have hlin : ((M : ℂ)⁻¹) * (w * ∑ r : Fin M, UnitAddTorus.mFourier (l.1 - k.1) (X r)) +
      ((M : ℂ)⁻¹) * (conj w * ∑ r : Fin M, conj (UnitAddTorus.mFourier (l.1 - k.1) (X r))) =
      w * (((M : ℂ)⁻¹) * ∑ r : Fin M, UnitAddTorus.mFourier (l.1 - k.1) (X r)) +
        conj w * conj (((M : ℂ)⁻¹) * ∑ r : Fin M, UnitAddTorus.mFourier (l.1 - k.1) (X r)) := by
    simp only [map_mul, map_inv₀, Complex.conj_natCast, map_sum]; ring
  rw [hM2, hlin] at hspec
  exact add_left_cancel (hspec.trans (add_zero 2).symm)

/-- Equivalence of the reconstructing property (`eq:recon`) and the exact `A = B = 1`
Marcinkiewicz–Zygmund identity (`eq:MZ`, `[BKPU22, Theorem 2.3]`). -/
theorem isReconstructingOn_iff_mz_eq_one {M : ℕ} (hM : 0 < M)
    (X : Fin M → UnitAddTorus (Fin d)) (I : Finset (Fin d → ℤ)) :
    IsReconstructingOn X I ↔
      ∀ c : I → ℂ, ((M : ℝ)⁻¹) *
        ∑ r : Fin M, ‖∑ k : I, c k * UnitAddTorus.mFourier k.1 (X r)‖ ^ 2 =
        ∑ k : I, ‖c k‖ ^ 2 := by
  classical
  constructor
  · intro hrec c
    let c' : (Fin d → ℤ) → ℂ := fun k ↦ if hk : k ∈ I then c ⟨k, hk⟩ else 0
    let f : UnitAddTorus (Fin d) → ℂ := fun x ↦ ∑ k ∈ I, c' k * UnitAddTorus.mFourier k x
    have hprojI : fourierProj I f = f := by
      ext x; simp only [fourierProj_apply, f]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [mFourierCoeff_trigPoly I c' k, ite_eq_left_of_eq_true _ _ (eq_true hk)]
    have hquad := hrec.average_norm_sq_fourierProj_sub (Finset.empty_subset I) f
    simp only [hprojI, fourierProj_empty, ContinuousMap.zero_apply, sub_zero] at hquad
    have hsum_eval : ∀ x, f x = ∑ k : I, c k * UnitAddTorus.mFourier k.1 x := fun x ↦
      (Finset.sum_coe_sort I fun k ↦ c' k * UnitAddTorus.mFourier k x).symm.trans
        (Finset.sum_congr rfl fun k _ ↦ by simp [c'])
    simp_rw [← hsum_eval]
    rw [hquad, l2NormSq_trigPoly, ← Finset.sum_coe_sort I fun k ↦ ‖c' k‖ ^ 2]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [c']
  · intro hmz m hm
    rcases mem_diffSet_iff.mp hm with ⟨l₀, hl₀, k₀, hk₀, rfl⟩
    have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    by_cases hlk : l₀ = k₀
    · subst hlk
      simp [sub_self, UnitAddTorus.mFourier_zero, hM_ne]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (sub_ne_zero.mpr hlk))]
      let k : I := ⟨k₀, hk₀⟩
      let l : I := ⟨l₀, hl₀⟩
      have hkl : k ≠ l := fun h ↦ hlk (congr_arg Subtype.val h).symm
      have h1 := mz_pair_eq_zero hM hmz hkl (by simp : ‖(1 : ℂ)‖ = 1)
      have hI := mz_pair_eq_zero hM hmz hkl (by simp : ‖Complex.I‖ = 1)
      simp only [map_one, one_mul, Complex.conj_I] at h1 hI
      set Q := ((M : ℂ)⁻¹) * ∑ r : Fin M, UnitAddTorus.mFourier (l.1 - k.1) (X r)
      calc Q = (1 / 2 : ℂ) * (Q + conj Q) -
            (Complex.I / 2 : ℂ) * (Complex.I * Q + -Complex.I * conj Q) := by
              ring_nf; rw [Complex.I_sq]; ring
        _ = 0 := by rw [h1, hI]; ring

/-- Sampling Fourier matrix `L ∈ ℂ^{n × I}` with entries `L_{r, k} = mFourier k (X r)`. -/
def fourierMatrix {n : ℕ} (I : Finset (Fin d → ℤ)) (X : Fin n → UnitAddTorus (Fin d)) :
    Matrix (Fin n) I ℂ :=
  Matrix.of fun r k ↦ UnitAddTorus.mFourier k.1 (X r)

@[simp]
lemma fourierMatrix_apply {n : ℕ} (I : Finset (Fin d → ℤ)) (X : Fin n → UnitAddTorus (Fin d))
    (r : Fin n) (k : I) :
    fourierMatrix I X r k = UnitAddTorus.mFourier k.1 (X r) := by
  unfold fourierMatrix; rfl

/-- Least-squares Fourier coefficient vector `(Lᴴ * L)⁻¹ *ᵥ (Lᴴ *ᵥ f(X))`. -/
def lsqFourierCoeff {n : ℕ} (I : Finset (Fin d → ℤ)) (X : Fin n → UnitAddTorus (Fin d))
    (f : UnitAddTorus (Fin d) → ℂ) : I → ℂ :=
  ((fourierMatrix I X)ᴴ * fourierMatrix I X)⁻¹ *ᵥ
    ((fourierMatrix I X)ᴴ *ᵥ fun r ↦ f (X r))

lemma lsqFourierCoeff_def {n : ℕ} (I : Finset (Fin d → ℤ))
    (X : Fin n → UnitAddTorus (Fin d)) (f : UnitAddTorus (Fin d) → ℂ) :
    lsqFourierCoeff I X f = ((fourierMatrix I X)ᴴ * fourierMatrix I X)⁻¹ *ᵥ
      ((fourierMatrix I X)ᴴ *ᵥ fun r ↦ f (X r)) := by
  unfold lsqFourierCoeff; rfl

/-- Discrete least-squares trigonometric polynomial approximation `S_{\bm X} f` in
`\mathrm{span}\{\mathrm{mFourier}\,k\}_{k \in I}`. -/
def lsqTrigApprox {n : ℕ} (I : Finset (Fin d → ℤ)) (X : Fin n → UnitAddTorus (Fin d))
    (f : UnitAddTorus (Fin d) → ℂ) : C(UnitAddTorus (Fin d), ℂ) :=
  ∑ k : I, lsqFourierCoeff I X f k • UnitAddTorus.mFourier k.1

@[simp]
lemma lsqTrigApprox_apply {n : ℕ} (I : Finset (Fin d → ℤ)) (X : Fin n → UnitAddTorus (Fin d))
    (f : UnitAddTorus (Fin d) → ℂ) (x : UnitAddTorus (Fin d)) :
    lsqTrigApprox I X f x =
      ∑ k : I, lsqFourierCoeff I X f k * UnitAddTorus.mFourier k.1 x := by
  simp [lsqTrigApprox]

/-- Approximated projected Fourier coefficient `\hat g_{\{1,\dots,t\}, \bm k}(\bm\xi)` (eq. 274)
obtained from the least-squares approximation of `x ↦ f (splitTorus ht x ξ)` on `X`. -/
def approxProjFourierCoeff {t n : ℕ} (ht : t ≤ d) (I : Finset (Fin t → ℤ))
    (X : Fin n → UnitAddTorus (Fin t)) (f : UnitAddTorus (Fin d) → ℂ)
    (k : Fin t → ℤ) (ξ : UnitAddTorus (Fin (d - t))) : ℂ :=
  UnitAddTorus.mFourierCoeff (lsqTrigApprox I X fun x ↦ f (splitTorus ht x ξ)) k

lemma approxProjFourierCoeff_def {t n : ℕ} (ht : t ≤ d) (I : Finset (Fin t → ℤ))
    (X : Fin n → UnitAddTorus (Fin t)) (f : UnitAddTorus (Fin d) → ℂ)
    (k : Fin t → ℤ) (ξ : UnitAddTorus (Fin (d - t))) :
    approxProjFourierCoeff ht I X f k ξ =
      UnitAddTorus.mFourierCoeff (lsqTrigApprox I X fun x ↦ f (splitTorus ht x ξ)) k := by
  unfold approxProjFourierCoeff; rfl

/-- Linearity of `lsqFourierCoeff` under subtraction. -/
lemma lsqFourierCoeff_sub {n : ℕ} (I : Finset (Fin d → ℤ)) (X : Fin n → UnitAddTorus (Fin d))
    (f g : UnitAddTorus (Fin d) → ℂ) :
    lsqFourierCoeff I X (fun x ↦ f x - g x) =
      lsqFourierCoeff I X f - lsqFourierCoeff I X g := by
  simp only [lsqFourierCoeff]
  have hvec : (fun r : Fin n ↦ f (X r) - g (X r)) =
      (fun r ↦ f (X r)) - (fun r ↦ g (X r)) := rfl
  rw [hvec, Matrix.mulVec_sub, Matrix.mulVec_sub]

/-- Linearity of `lsqTrigApprox` under subtraction. -/
lemma lsqTrigApprox_sub {n : ℕ} (I : Finset (Fin d → ℤ)) (X : Fin n → UnitAddTorus (Fin d))
    (f g : UnitAddTorus (Fin d) → ℂ) :
    lsqTrigApprox I X (fun x ↦ f x - g x) =
      lsqTrigApprox I X f - lsqTrigApprox I X g := by
  ext x
  simp [lsqFourierCoeff_sub, sub_mul, Finset.sum_sub_distrib]

/-- Reproduction of trigonometric polynomials supported on `I` when `Lᴴ * L` is invertible. -/
theorem lsqTrigApprox_fourierProj_of_isUnit {n : ℕ} {I : Finset (Fin d → ℤ)}
    {X : Fin n → UnitAddTorus (Fin d)}
    (hunit : IsUnit ((fourierMatrix I X)ᴴ * fourierMatrix I X))
    (f : UnitAddTorus (Fin d) → ℂ) :
    lsqTrigApprox I X (fourierProj I f) = fourierProj I f := by
  set L := fourierMatrix I X
  set c : I → ℂ := fun k ↦ UnitAddTorus.mFourierCoeff f k.1
  have hsample : (fun r : Fin n ↦ fourierProj I f (X r)) = L *ᵥ c := by
    ext r
    simp only [fourierProj_apply, Matrix.mulVec, dotProduct, c]
    exact (Finset.sum_coe_sort I fun k ↦
      UnitAddTorus.mFourierCoeff f k * UnitAddTorus.mFourier k (X r)).symm.trans
      (Finset.sum_congr rfl fun k _ ↦ mul_comm _ _)
  have hcoeff : lsqFourierCoeff I X (fourierProj I f) = c := by
    simp only [lsqFourierCoeff, L, hsample, Matrix.mulVec_mulVec]
    rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
  ext x
  simp only [lsqTrigApprox_apply, hcoeff, c, fourierProj_apply]
  exact Finset.sum_coe_sort I fun k ↦
    UnitAddTorus.mFourierCoeff f k * UnitAddTorus.mFourier k x

/-- Variational characterization of `lsqTrigApprox` (Section 2.2): when `Lᴴ * L` is invertible,
`lsqTrigApprox I X f` minimizes the discrete squared error `∑ r, ‖g (X r) - f (X r)‖ ^ 2` over all
trigonometric polynomials `g` supported on `I`. -/
theorem lsqTrigApprox_minimizes {n : ℕ} {I : Finset (Fin d → ℤ)}
    {X : Fin n → UnitAddTorus (Fin d)}
    (hunit : IsUnit ((fourierMatrix I X)ᴴ * fourierMatrix I X))
    (f : UnitAddTorus (Fin d) → ℂ) (c : I → ℂ) :
    ∑ r : Fin n, ‖lsqTrigApprox I X f (X r) - f (X r)‖ ^ 2 ≤
      ∑ r : Fin n, ‖(∑ k : I, c k * UnitAddTorus.mFourier k.1 (X r)) - f (X r)‖ ^ 2 := by
  let L : Matrix (Fin n) I ℂ := fourierMatrix I X
  let c₀ : I → ℂ := lsqFourierCoeff I X f
  let y : Fin n → ℂ := fun r ↦ f (X r)
  let δ : I → ℂ := c - c₀
  have hGc : (Lᴴ * L) *ᵥ c₀ = Lᴴ *ᵥ y := by
    change (Lᴴ * L) *ᵥ ((Lᴴ * L)⁻¹ *ᵥ (Lᴴ *ᵥ y)) = Lᴴ *ᵥ y
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
      Matrix.one_mulVec]
  have horth : star (L *ᵥ δ) ⬝ᵥ (L *ᵥ c₀ - y) = 0 := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      hGc, sub_self, dotProduct_zero]
  have horth' : star (L *ᵥ c₀ - y) ⬝ᵥ (L *ᵥ δ) = 0 := by
    have hconj : star (L *ᵥ c₀ - y) ⬝ᵥ (L *ᵥ δ) = conj (star (L *ᵥ δ) ⬝ᵥ (L *ᵥ c₀ - y)) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, map_sum, map_mul,
        starRingEnd_self_apply]
      exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    rw [hconj, horth, map_zero]
  have hpyth : ∑ r : Fin n, ‖(L *ᵥ c₀ - y) r + (L *ᵥ δ) r‖ ^ 2 =
      (∑ r : Fin n, ‖(L *ᵥ c₀ - y) r‖ ^ 2) + ∑ r : Fin n, ‖(L *ᵥ δ) r‖ ^ 2 := by
    apply Complex.ofReal_injective; push_cast
    have hdot : ∀ w : Fin n → ℂ, (∑ r : Fin n, ((‖w r‖ : ℂ) ^ 2)) = star w ⬝ᵥ w := fun w ↦
      Finset.sum_congr rfl fun r _ ↦ (Complex.conj_mul' (w r)).symm
    have hadd_sum : (∑ r : Fin n, ((‖(L *ᵥ c₀ - y) r + (L *ᵥ δ) r‖ : ℂ) ^ 2)) =
        ∑ r : Fin n, ((‖((L *ᵥ c₀ - y) + L *ᵥ δ) r‖ : ℂ) ^ 2) := rfl
    rw [hadd_sum, hdot ((L *ᵥ c₀ - y) + L *ᵥ δ), hdot, hdot, star_add, add_dotProduct,
      dotProduct_add, dotProduct_add, horth, horth']
    ring
  have hmulVec : ∀ (v : I → ℂ) (r : Fin n),
      (L *ᵥ v) r = ∑ k : I, v k * UnitAddTorus.mFourier k.1 (X r) := fun v r ↦
    Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hLc₀ : ∀ r : Fin n, (L *ᵥ c₀ - y) r = lsqTrigApprox I X f (X r) - f (X r) := fun r ↦ by
    simp only [Pi.sub_apply, lsqTrigApprox_apply, c₀, y, hmulVec]
  have hLc : ∀ r : Fin n,
      (L *ᵥ c₀ - y) r + (L *ᵥ δ) r =
        (∑ k : I, c k * UnitAddTorus.mFourier k.1 (X r)) - f (X r) := fun r ↦ by
    have hvec : (L *ᵥ c₀ - y) + L *ᵥ δ = L *ᵥ c - y := by
      change (L *ᵥ c₀ - y) + L *ᵥ (c - c₀) = L *ᵥ c - y; rw [Matrix.mulVec_sub]; abel
    rw [← Pi.add_apply (L *ᵥ c₀ - y) (L *ᵥ δ), hvec]
    simp only [Pi.sub_apply, y, hmulVec]
  simp_rw [← hLc₀, ← hLc, hpyth]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma posDef_ofReal_smul_one {ι : Type*} [DecidableEq ι] {c : ℝ}
    (hc : 0 < c) : (Complex.ofReal c • (1 : Matrix ι ι ℂ)).PosDef := by
  have heq : Complex.ofReal c • (1 : Matrix ι ι ℂ) =
      Matrix.diagonal (fun _ : ι ↦ Complex.ofReal c) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [heq]
  exact Matrix.PosDef.diagonal fun _ ↦ Complex.zero_lt_real.mpr hc

/-- If `Lᴴ * L ≥ (n / 2) • 1` with `n > 0`, then `Lᴴ * L` is invertible and
`‖S_{\bm X} h‖_{L^2}^2 ≤ (2 / n) * ∑ r, ‖h (X r)‖^2`. -/
theorem l2NormSq_lsqTrigApprox_le_of_loewner {n : ℕ} (hn : 0 < n) {I : Finset (Fin d → ℤ)}
    {X : Fin n → UnitAddTorus (Fin d)}
    (hloew : Complex.ofReal ((n : ℝ) / 2) • (1 : Matrix I I ℂ) ≤
      (fourierMatrix I X)ᴴ * fourierMatrix I X)
    (h : UnitAddTorus (Fin d) → ℂ) :
    IsUnit ((fourierMatrix I X)ᴴ * fourierMatrix I X) ∧
      l2NormSq (lsqTrigApprox I X h) ≤ (2 / (n : ℝ)) * ∑ r : Fin n, ‖h (X r)‖ ^ 2 := by
  classical
  set G : Matrix I I ℂ := (fourierMatrix I X)ᴴ * fourierMatrix I X
  set L : Matrix (Fin n) I ℂ := fourierMatrix I X
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hG_posdef : G.PosDef := by
    have hadd : Complex.ofReal ((n : ℝ) / 2) • (1 : Matrix I I ℂ) +
        (G - Complex.ofReal ((n : ℝ) / 2) • (1 : Matrix I I ℂ)) = G :=
      add_sub_cancel _ _
    rw [← hadd]
    exact (posDef_ofReal_smul_one (half_pos hn_pos)).add_posSemidef (Matrix.le_iff.mp hloew)
  have hunit : IsUnit G := hG_posdef.isUnit
  refine ⟨hunit, ?_⟩
  set c : I → ℂ := lsqFourierCoeff I X h
  set y : Fin n → ℂ := fun r ↦ h (X r)
  have hGc : G *ᵥ c = Lᴴ *ᵥ y := by
    change G *ᵥ (G⁻¹ *ᵥ (Lᴴ *ᵥ y)) = Lᴴ *ᵥ y
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
      Matrix.one_mulVec]
  have hquad_lo : ((n : ℝ) / 2) * ∑ k : I, ‖c k‖ ^ 2 ≤
      (star c ⬝ᵥ (G *ᵥ c)).re := by
    have hdiff_psd : (G - Complex.ofReal ((n : ℝ) / 2) • (1 : Matrix I I ℂ)).PosSemidef :=
      Matrix.le_iff.mp hloew
    have hre := hdiff_psd.re_dotProduct_nonneg c
    have hexpand : star c ⬝ᵥ ((G - Complex.ofReal ((n : ℝ) / 2) • (1 : Matrix I I ℂ)) *ᵥ c) =
        star c ⬝ᵥ (G *ᵥ c) - Complex.ofReal ((n : ℝ) / 2) * (star c ⬝ᵥ c) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
        Matrix.one_mulVec, smul_eq_mul]
    rw [hexpand] at hre
    change 0 ≤ (star c ⬝ᵥ (G *ᵥ c) - Complex.ofReal ((n : ℝ) / 2) * (star c ⬝ᵥ c)).re at hre
    rw [Complex.sub_re] at hre
    have hstar_self : (Complex.ofReal ((n : ℝ) / 2) * (star c ⬝ᵥ c)).re =
        ((n : ℝ) / 2) * ∑ k : I, ‖c k‖ ^ 2 := by
      have hdot : star c ⬝ᵥ c = ∑ k : I, ((‖c k‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, Complex.star_def]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        push_cast
        exact Complex.conj_mul' (c k)
      rw [hdot, Complex.re_ofReal_mul]
      norm_cast
    linarith
  have hLc_norm_sq : ∑ r : Fin n, ‖(L *ᵥ c) r‖ ^ 2 = (star c ⬝ᵥ (G *ᵥ c)).re := by
    have h1 : star (L *ᵥ c) ⬝ᵥ (L *ᵥ c) = star c ⬝ᵥ (G *ᵥ c) := by
      change star (L *ᵥ c) ⬝ᵥ (L *ᵥ c) = star c ⬝ᵥ ((Lᴴ * L) *ᵥ c)
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        ← Matrix.dotProduct_mulVec]
    have h2 : (star (L *ᵥ c) ⬝ᵥ (L *ᵥ c)).re = ∑ r : Fin n, ‖(L *ᵥ c) r‖ ^ 2 := by
      have hdot : star (L *ᵥ c) ⬝ᵥ (L *ᵥ c) = ∑ r : Fin n, ((‖(L *ᵥ c) r‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, Complex.star_def]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        push_cast
        exact Complex.conj_mul' ((L *ᵥ c) r)
      rw [hdot]
      norm_cast
    rw [← h2, h1]
  have hinner_ub : (star c ⬝ᵥ (G *ᵥ c)).re ≤
      Real.sqrt (∑ r : Fin n, ‖(L *ᵥ c) r‖ ^ 2) * Real.sqrt (∑ r : Fin n, ‖y r‖ ^ 2) := by
    rw [hGc]
    have hdot : star c ⬝ᵥ (Lᴴ *ᵥ y) = star (L *ᵥ c) ⬝ᵥ y := by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]
    rw [hdot]
    calc (star (L *ᵥ c) ⬝ᵥ y).re
        ≤ ‖star (L *ᵥ c) ⬝ᵥ y‖ := Complex.re_le_norm _
      _ ≤ ∑ r : Fin n, ‖star (L *ᵥ c) r * y r‖ := norm_sum_le _ _
      _ = ∑ r : Fin n, ‖(L *ᵥ c) r‖ * ‖y r‖ := by simp
      _ ≤ Real.sqrt (∑ r : Fin n, ‖(L *ᵥ c) r‖ ^ 2) * Real.sqrt (∑ r : Fin n, ‖y r‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
  have hquad_le_y : (star c ⬝ᵥ (G *ᵥ c)).re ≤ ∑ r : Fin n, ‖y r‖ ^ 2 := by
    have hnonneg : 0 ≤ (star c ⬝ᵥ (G *ᵥ c)).re := by rw [← hLc_norm_sq]; positivity
    have hsq_le : ((star c ⬝ᵥ (G *ᵥ c)).re) ^ 2 ≤
        (star c ⬝ᵥ (G *ᵥ c)).re * ∑ r : Fin n, ‖y r‖ ^ 2 := by
      calc ((star c ⬝ᵥ (G *ᵥ c)).re) ^ 2
          ≤ (Real.sqrt (∑ r : Fin n, ‖(L *ᵥ c) r‖ ^ 2) *
              Real.sqrt (∑ r : Fin n, ‖y r‖ ^ 2)) ^ 2 :=
            pow_le_pow_left₀ hnonneg hinner_ub 2
        _ = (∑ r : Fin n, ‖(L *ᵥ c) r‖ ^ 2) * (∑ r : Fin n, ‖y r‖ ^ 2) := by
            rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        _ = (star c ⬝ᵥ (G *ᵥ c)).re * ∑ r : Fin n, ‖y r‖ ^ 2 := by rw [hLc_norm_sq]
    by_cases hzero : (star c ⬝ᵥ (G *ᵥ c)).re = 0
    · rw [hzero]; positivity
    · have hpos := lt_of_le_of_ne hnonneg (Ne.symm hzero)
      nlinarith
  have hc_sum_le : ∑ k : I, ‖c k‖ ^ 2 ≤ (2 / (n : ℝ)) * ∑ r : Fin n, ‖y r‖ ^ 2 := by
    have h1 := hquad_lo.trans hquad_le_y
    calc ∑ k : I, ‖c k‖ ^ 2
        = (2 / (n : ℝ)) * (((n : ℝ) / 2) * ∑ k : I, ‖c k‖ ^ 2) := by field_simp
      _ ≤ (2 / (n : ℝ)) * ∑ r : Fin n, ‖y r‖ ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  have hl2_eq : l2NormSq (lsqTrigApprox I X h) = ∑ k : I, ‖c k‖ ^ 2 := by
    have hrew : (⇑(lsqTrigApprox I X h) : UnitAddTorus (Fin d) → ℂ) =
        fun x ↦ ∑ k ∈ I, (if hk : k ∈ I then c ⟨k, hk⟩ else 0) * UnitAddTorus.mFourier k x := by
      ext x
      simp only [lsqTrigApprox_apply, c]
      rw [← Finset.sum_coe_sort I fun k ↦
        (if hk : k ∈ I then lsqFourierCoeff I X h ⟨k, hk⟩ else 0) * UnitAddTorus.mFourier k x]
      refine Finset.sum_congr rfl fun k _ ↦ by simp
    rw [hrew, l2NormSq_trigPoly, ← Finset.sum_coe_sort I fun k ↦
      ‖if hk : k ∈ I then c ⟨k, hk⟩ else 0‖ ^ 2]
    refine Finset.sum_congr rfl fun k _ ↦ by simp
  rw [hl2_eq]
  exact hc_sum_le

private lemma l2NormSq_sub_fourierProj_add_trigPoly {f : UnitAddTorus (Fin d) → ℂ}
    (hf : MemLp f 2 (torusVolume d)) (I : Finset (Fin d → ℤ))
    (dvec : (Fin d → ℤ) → ℂ) :
    l2NormSq (fun x ↦ (f x - fourierProj I f x) +
        ∑ k ∈ I, dvec k * UnitAddTorus.mFourier k x) =
      l2NormSq (fun x ↦ f x - fourierProj I f x) +
        l2NormSq (fun x ↦ ∑ k ∈ I, dvec k * UnitAddTorus.mFourier k x) := by
  classical
  have horth_term : ∀ k ∈ I,
      ∫ x : UnitAddTorus (Fin d),
        conj (f x - fourierProj I f x) * (dvec k * UnitAddTorus.mFourier k x)
          ∂(torusVolume d) = 0 := by
    intro k hk
    have hcoeff0 : UnitAddTorus.mFourierCoeff (fun x ↦ f x - fourierProj I f x) k = 0 := by
      rw [UnitAddTorus.mFourierCoeff]
      have hsub_int : (fun x ↦ UnitAddTorus.mFourier (-k) x • (f x - fourierProj I f x)) =
          fun x ↦ UnitAddTorus.mFourier (-k) x • f x -
            UnitAddTorus.mFourier (-k) x • fourierProj I f x := by
        ext x; rw [smul_sub]
      rw [hsub_int, integral_sub]
      · have hp : ∫ x : UnitAddTorus (Fin d),
            UnitAddTorus.mFourier (-k) x • fourierProj I f x ∂(torusVolume d) =
            UnitAddTorus.mFourierCoeff f k := by
          have hc := mFourierCoeff_trigPoly I (UnitAddTorus.mFourierCoeff f) k
          rw [ite_eq_left_of_eq_true _ _ (eq_true hk)] at hc
          simpa only [UnitAddTorus.mFourierCoeff, fourierProj_apply] using hc
        rw [hp]
        exact sub_self _
      · exact (continuousMap_memLp_rl (UnitAddTorus.mFourier (-k))).integrable_mul hf
      · exact (continuousMap_memLp_rl (UnitAddTorus.mFourier (-k))).integrable_mul
          (continuousMap_memLp_rl (fourierProj I f))
    have hconj_eq : (∫ x : UnitAddTorus (Fin d),
        conj (f x - fourierProj I f x) * (dvec k * UnitAddTorus.mFourier k x)
          ∂(torusVolume d)) =
        dvec k * conj (UnitAddTorus.mFourierCoeff (fun x ↦ f x - fourierProj I f x) k) := by
      have hrew : (fun x : UnitAddTorus (Fin d) ↦
          conj (f x - fourierProj I f x) * (dvec k * UnitAddTorus.mFourier k x)) =
          fun x ↦ dvec k * conj (UnitAddTorus.mFourier (-k) x • (f x - fourierProj I f x)) := by
        ext x
        rw [smul_eq_mul, map_mul, UnitAddTorus.mFourier_neg, starRingEnd_self_apply]
        ring
      rw [hrew, integral_const_mul, integral_conj]
      rfl
    rw [hconj_eq, hcoeff0, map_zero, mul_zero]
  have hnorm_sq : ∀ x : UnitAddTorus (Fin d),
      ‖(f x - fourierProj I f x) + ∑ k ∈ I, dvec k * UnitAddTorus.mFourier k x‖ ^ 2 =
        (‖f x - fourierProj I f x‖ ^ 2 + ‖∑ k ∈ I, dvec k * UnitAddTorus.mFourier k x‖ ^ 2) +
          2 * (conj (f x - fourierProj I f x) *
            ∑ k ∈ I, dvec k * UnitAddTorus.mFourier k x).re := by
    intro x
    set a := f x - fourierProj I f x
    set b := ∑ k ∈ I, dvec k * UnitAddTorus.mFourier k x
    have hre : (conj (a + b) * (a + b)).re =
        (conj a * a).re + (conj b * b).re + 2 * (conj a * b).re := by
      have hexp : conj (a + b) * (a + b) =
          conj a * a + conj b * b + (conj a * b + conj (conj a * b)) := by
        simp only [map_add, map_mul, starRingEnd_self_apply]; ring
      rw [hexp, Complex.add_re, Complex.add_re, Complex.add_re, Complex.conj_re]
      ring
    have hnsq : ∀ z : ℂ, ‖z‖ ^ 2 = (conj z * z).re := fun z ↦ by
      have h := congr_arg Complex.re (Complex.conj_mul' z).symm
      rwa [← Complex.ofReal_pow, Complex.ofReal_re] at h
    rw [hnsq (a + b), hnsq a, hnsq b, hre]
  have hint_a : Integrable (fun x ↦ ‖f x - fourierProj I f x‖ ^ 2) (torusVolume d) :=
    memLp_integrable_norm_sq_rl (hf.sub (continuousMap_memLp_rl (fourierProj I f)))
  have hint_b : Integrable (fun x ↦ ‖∑ k ∈ I, dvec k * UnitAddTorus.mFourier k x‖ ^ 2)
      (torusVolume d) :=
    memLp_integrable_norm_sq_rl
      (continuousMap_memLp_rl ⟨fun x ↦ ∑ k ∈ I, dvec k * UnitAddTorus.mFourier k x, by fun_prop⟩)
  have hint_term : ∀ k ∈ I, Integrable (fun x ↦ conj (f x - fourierProj I f x) *
      (dvec k * UnitAddTorus.mFourier k x)) (torusVolume d) := by
    intro k _
    have hsub := hf.sub (continuousMap_memLp_rl (fourierProj I f))
    have hmem1 : MemLp (fun x ↦ conj (f x - fourierProj I f x)) 2 (torusVolume d) :=
      hsub.star
    exact hmem1.integrable_mul
      (continuousMap_memLp_rl ⟨fun x ↦ dvec k * UnitAddTorus.mFourier k x, by fun_prop⟩)
  have hint_sum : Integrable (fun x ↦ conj (f x - fourierProj I f x) *
      ∑ k ∈ I, dvec k * UnitAddTorus.mFourier k x) (torusVolume d) := by
    simp_rw [Finset.mul_sum]
    exact integrable_finsetSum I hint_term
  have hint_cross : Integrable (fun x ↦ 2 * (conj (f x - fourierProj I f x) *
      ∑ k ∈ I, dvec k * UnitAddTorus.mFourier k x).re) (torusVolume d) :=
    (Complex.reCLM.integrable_comp hint_sum).const_mul 2
  rw [l2NormSq_def, l2NormSq_def, l2NormSq_def]
  simp_rw [hnorm_sq]
  rw [integral_add (f := fun x ↦ ‖f x - fourierProj I f x‖ ^ 2 +
      ‖∑ k ∈ I, dvec k * UnitAddTorus.mFourier k x‖ ^ 2) (hint_a.add hint_b) hint_cross,
    integral_add hint_a hint_b]
  have hcross0 : ∫ x : UnitAddTorus (Fin d),
      2 * (conj (f x - fourierProj I f x) *
        ∑ k ∈ I, dvec k * UnitAddTorus.mFourier k x).re ∂(torusVolume d) = 0 := by
    rw [integral_const_mul]
    have hre_int : (∫ x : UnitAddTorus (Fin d),
        (conj (f x - fourierProj I f x) *
          ∑ k ∈ I, dvec k * UnitAddTorus.mFourier k x).re ∂(torusVolume d)) =
        (∫ x : UnitAddTorus (Fin d),
          conj (f x - fourierProj I f x) *
            ∑ k ∈ I, dvec k * UnitAddTorus.mFourier k x ∂(torusVolume d)).re :=
      Complex.reCLM.integral_comp_comm hint_sum
    rw [hre_int]
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum I hint_term, Finset.sum_congr rfl horth_term, Finset.sum_const_zero]
    simp
  rw [hcross0, add_zero]

/-- Pythagorean identity for $L^2(\mathbb{T}^d)$ approximation by a finite trigonometric polynomial
supported on `I` (Introduction, eq. 76–77). -/
theorem l2NormSq_sub_trigPoly {f : UnitAddTorus (Fin d) → ℂ} (hf : MemLp f 2 (torusVolume d))
    (I : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    l2NormSq (fun x ↦ f x - ∑ k ∈ I, c k * UnitAddTorus.mFourier k x) =
      l2NormSq (fun x ↦ f x - fourierProj I f x) +
        l2NormSq (fun x ↦ fourierProj I f x - ∑ k ∈ I, c k * UnitAddTorus.mFourier k x) := by
  set dvec : (Fin d → ℤ) → ℂ := fun k ↦ UnitAddTorus.mFourierCoeff f k - c k
  have hdiff1 : (fun x ↦ fourierProj I f x - ∑ k ∈ I, c k * UnitAddTorus.mFourier k x) =
      fun x ↦ ∑ k ∈ I, dvec k * UnitAddTorus.mFourier k x := by
    ext x; simp only [fourierProj_apply, dvec, sub_mul, Finset.sum_sub_distrib]
  have hdiff2 : (fun x ↦ f x - ∑ k ∈ I, c k * UnitAddTorus.mFourier k x) =
      fun x ↦ (f x - fourierProj I f x) + ∑ k ∈ I, dvec k * UnitAddTorus.mFourier k x := by
    ext x; rw [← congr_fun hdiff1 x]; ring
  rw [hdiff2, hdiff1]
  exact l2NormSq_sub_fourierProj_add_trigPoly hf I dvec

/-- Error splitting (eq. 584–599): when `Lᴴ * L ≥ (n / 2) • 1` with `n > 0` and `I ⊆ I_M`,
`‖f - S_{\bm X} f‖_{L^2}^2 ≤ ‖f - P_I f‖_{L^2}^2 + (4 / n) ∑ r |(P_I f - P_{I_M} f)(X r)|^2 +
(4 / n) ∑ r |(f - P_{I_M} f)(X r)|^2`. -/
theorem l2NormSq_sub_lsqTrigApprox_le {n : ℕ} (hn : 0 < n) {I I_M : Finset (Fin d → ℤ)}
    (_hsub : I ⊆ I_M) {X : Fin n → UnitAddTorus (Fin d)}
    (hloew : Complex.ofReal ((n : ℝ) / 2) • (1 : Matrix I I ℂ) ≤
      (fourierMatrix I X)ᴴ * fourierMatrix I X)
    {f : UnitAddTorus (Fin d) → ℂ} (hf : MemLp f 2 (torusVolume d)) :
    l2NormSq (fun x ↦ f x - lsqTrigApprox I X f x) ≤
      l2NormSq (fun x ↦ f x - fourierProj I f x) +
        (4 / (n : ℝ)) * ∑ r : Fin n, ‖fourierProj I f (X r) - fourierProj I_M f (X r)‖ ^ 2 +
        (4 / (n : ℝ)) * ∑ r : Fin n, ‖f (X r) - fourierProj I_M f (X r)‖ ^ 2 := by
  classical
  have hunit : IsUnit ((fourierMatrix I X)ᴴ * fourierMatrix I X) :=
    (l2NormSq_lsqTrigApprox_le_of_loewner hn hloew f).1
  let c₀ : (Fin d → ℤ) → ℂ := fun k ↦
    if hk : k ∈ I then lsqFourierCoeff I X f ⟨k, hk⟩ else 0
  have hlsq_sum : (fun x ↦ lsqTrigApprox I X f x) =
      fun x ↦ ∑ k ∈ I, c₀ k * UnitAddTorus.mFourier k x := funext fun x ↦ by
    simp only [lsqTrigApprox_apply, c₀]
    rw [← Finset.sum_coe_sort I fun k ↦
      (if hk : k ∈ I then lsqFourierCoeff I X f ⟨k, hk⟩ else 0) * UnitAddTorus.mFourier k x]
    exact Finset.sum_congr rfl fun k _ ↦ by simp
  have hpyth : l2NormSq (fun x ↦ f x - lsqTrigApprox I X f x) =
      l2NormSq (fun x ↦ f x - fourierProj I f x) +
        l2NormSq (fun x ↦ fourierProj I f x - lsqTrigApprox I X f x) := by
    simp_rw [hlsq_sum]; exact l2NormSq_sub_trigPoly hf I c₀
  set g1 := lsqTrigApprox I X (fun y ↦ fourierProj I f y - fourierProj I_M f y)
  set g2 := lsqTrigApprox I X (fun y ↦ fourierProj I_M f y - f y)
  have hsplit_proj : l2NormSq (fun x ↦ fourierProj I f x - lsqTrigApprox I X f x) ≤
      2 * l2NormSq g1 + 2 * l2NormSq g2 := by
    have hrep := lsqTrigApprox_fourierProj_of_isUnit hunit f
    have hrew : (fun x ↦ fourierProj I f x - lsqTrigApprox I X f x) = fun x ↦ g1 x + g2 x := by
      ext x; simp only [g1, g2, lsqTrigApprox_sub, hrep, ContinuousMap.sub_apply]; ring
    have hint : ∀ g : C(UnitAddTorus (Fin d), ℂ),
        Integrable (fun x ↦ 2 * ‖g x‖ ^ 2) (torusVolume d) := fun g ↦
      (memLp_integrable_norm_sq_rl (continuousMap_memLp_rl g)).const_mul 2
    rw [hrew, l2NormSq_def, l2NormSq_def, l2NormSq_def, ← integral_const_mul,
      ← integral_const_mul, ← integral_add (hint g1) (hint g2)]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((hint g1).add (hint g2)) (Filter.Eventually.of_forall fun x ↦ ?_)
    have htri : ‖g1 x + g2 x‖ ≤ ‖g1 x‖ + ‖g2 x‖ := norm_add_le _ _
    calc ‖g1 x + g2 x‖ ^ 2 ≤ (‖g1 x‖ + ‖g2 x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ 2 * ‖g1 x‖ ^ 2 + 2 * ‖g2 x‖ ^ 2 := by nlinarith [sq_nonneg (‖g1 x‖ - ‖g2 x‖)]
  have hb1 : l2NormSq g1 ≤
      (2 / (n : ℝ)) * ∑ r : Fin n, ‖fourierProj I f (X r) - fourierProj I_M f (X r)‖ ^ 2 :=
    (l2NormSq_lsqTrigApprox_le_of_loewner hn hloew _).2
  have hb2 : l2NormSq g2 ≤
      (2 / (n : ℝ)) * ∑ r : Fin n, ‖f (X r) - fourierProj I_M f (X r)‖ ^ 2 := by
    have hraw := (l2NormSq_lsqTrigApprox_le_of_loewner hn hloew
      (fun y ↦ fourierProj I_M f y - f y)).2
    simpa only [norm_sub_rev] using hraw
  calc l2NormSq (fun x ↦ f x - lsqTrigApprox I X f x)
      = l2NormSq (fun x ↦ f x - fourierProj I f x) +
          l2NormSq (fun x ↦ fourierProj I f x - lsqTrigApprox I X f x) := hpyth
    _ ≤ l2NormSq (fun x ↦ f x - fourierProj I f x) + (2 * l2NormSq g1 + 2 * l2NormSq g2) := by
          linarith
    _ ≤ l2NormSq (fun x ↦ f x - fourierProj I f x) +
          (2 * ((2 / (n : ℝ)) * ∑ r : Fin n,
              ‖fourierProj I f (X r) - fourierProj I_M f (X r)‖ ^ 2) +
            2 * ((2 / (n : ℝ)) * ∑ r : Fin n,
              ‖f (X r) - fourierProj I_M f (X r)‖ ^ 2)) := by linarith
    _ = l2NormSq (fun x ↦ f x - fourierProj I f x) +
          (4 / (n : ℝ)) * ∑ r : Fin n, ‖fourierProj I f (X r) - fourierProj I_M f (X r)‖ ^ 2 +
          (4 / (n : ℝ)) * ∑ r : Fin n, ‖f (X r) - fourierProj I_M f (X r)‖ ^ 2 := by ring

end Rank1LatticesAndLeastSquares

end Papers.arxiv_2303_17541
