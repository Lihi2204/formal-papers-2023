module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debraj Chakrabarti, Isaac Cinzori, Ishani
   Gaidhane, Jonathan Gregory, Mary Wright, "Bergman kernels of monomial polyhedra",
   arXiv:2308.05834, https://arxiv.org/abs/2308.05834, DOI:
   https://doi.org/10.1016/j.jmaa.2023.127723. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_05834.BinomialIrreducibility
public import Papers.arxiv_2308_05834.PolyhedronQuotient

/-!
# Algebraic Reduction of the Deck-Averaged Bergman Kernel Sum

Algebraic simplification of the deck-averaged rational function $L(E) = \Lambda(E) / \Delta(E)$
from Sections 4.3–4.4 of Chakrabarti–Cinzori–Gaidhane–Gregory–Wright: clearing denominators via the
triangle-weight generating identity, character orthogonality over the monomial deck group $\Gamma$,
factorization of $\Lambda(E)$ and $\Delta(E)$ through $t = E^A$, reduction to the polynomial ratio
$N_B(t) / D_B(t)$, and exact evaluation $N_B(1, \dots, 1) = (\det B)^{n + 1}$.

## Main declarations

* `monomialDeckSum`, `monomialDelta`, `monomialLambda`: the rational deck sum $L(E)$, polynomial
  denominator $\Delta(E)$, and polynomial numerator $\Lambda(E)$ of Section 4.3.
* `monomialDeckSum_mul_monomialDelta`: clearing denominators $L(E) \Delta(E) = \Lambda(E)$.
* `forall_deck_vecZPow_eq_one_iff`: character orthogonality $\forall \gamma \in \Gamma,\;
  \gamma^\theta = 1 \iff \exists m \in \mathbb{Z}^n,\; \theta = m A$.
* `monomialLambda_eq_det_mul_tsum`, `monomialDelta_eq_prod_zpow`, `monomialDeckSum_eq_rational`:
  factorization through $t = \phi_{\mathrm{adj}\, B}(E)$ and reduction to $N_B(t) / D_B(t)$.
* `aeval_ones_monomialNumeratorPoly`: exact evaluation $N_B(1, \dots, 1) = (\det B)^{n + 1}$.

## Source correspondence (`main.tex`)

* Eqs. (4.11), (4.17), (4.18), (4.20): `monomialDeckSum`, `monomialDelta`, `monomialLambda`,
  `monomialDeckSum_mul_monomialDelta`.
* Eqs. (4.23), (4.24), (4.29), (4.30): `forall_deck_vecZPow_eq_one_iff`,
  `monomialLambda_eq_det_mul_tsum`, `monomialDelta_eq_prod_zpow`.
* Eqs. (4.31), (4.35), (4.38): `monomialDeckSum_eq_rational`.
-/

public section

open Complex Filter Function Metric Set
open scoped BigOperators ComplexConjugate Matrix Topology

namespace Papers.arxiv_2308_05834

section AlgebraicReduction

/-- The deck-averaged rational function
$L(E) = \sum_{\gamma \in \Gamma} \prod_{j=1}^n \frac{\overline{\gamma_j} E_j}
{(1 - \overline{\gamma_j} E_j)^2}$ of Eq. (4.11). -/
noncomputable def monomialDeckSum {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (E : EuclideanSpace ℂ (Fin n)) : ℂ :=
  ∑' γ : monomialDeckSubgroup (monomialAdjugateNat B),
    ∏ j : Fin n, (conj (γ.1 j : ℂ) * E j) / (1 - conj (γ.1 j : ℂ) * E j) ^ 2

theorem monomialDeckSum_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (E : EuclideanSpace ℂ (Fin n)) :
    monomialDeckSum B E = ∑' γ : monomialDeckSubgroup (monomialAdjugateNat B),
      ∏ j : Fin n, (conj (γ.1 j : ℂ) * E j) / (1 - conj (γ.1 j : ℂ) * E j) ^ 2 := by rfl

/-- The denominator polynomial $\Delta(E) = \prod_{j=1}^n (1 - E_j^{\det B})^2$ of
Eq. (4.18). -/
noncomputable def monomialDelta {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (E : EuclideanSpace ℂ (Fin n)) : ℂ :=
  ∏ j : Fin n, (1 - E j ^ B.det.natAbs) ^ 2

theorem monomialDelta_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (E : EuclideanSpace ℂ (Fin n)) :
    monomialDelta B E = ∏ j : Fin n, (1 - E j ^ B.det.natAbs) ^ 2 := by rfl

/-- The numerator polynomial
$\Lambda(E) = \sum_{\gamma \in \Gamma} \prod_{j=1}^n
\left(\overline{\gamma_j} E_j \sum_{r=0}^{2\det B - 2}
\mathrm{D}_{\det B}(r) (\overline{\gamma_j} E_j)^r\right)$ of Eq. (4.20). -/
noncomputable def monomialLambda {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (E : EuclideanSpace ℂ (Fin n)) : ℂ :=
  ∑' γ : monomialDeckSubgroup (monomialAdjugateNat B),
    ∏ j : Fin n, (conj (γ.1 j : ℂ) * E j *
      ∑ r ∈ Finset.Icc (0 : ℤ) (2 * B.det - 2),
        (triangleWeight B.det r : ℂ) * (conj (γ.1 j : ℂ) * E j) ^ r)

theorem monomialLambda_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (E : EuclideanSpace ℂ (Fin n)) :
    monomialLambda B E = ∑' γ : monomialDeckSubgroup (monomialAdjugateNat B),
      ∏ j : Fin n, (conj (γ.1 j : ℂ) * E j *
        ∑ r ∈ Finset.Icc (0 : ℤ) (2 * B.det - 2),
          (triangleWeight B.det r : ℂ) * (conj (γ.1 j : ℂ) * E j) ^ r) := by rfl

private lemma det_monomialAdjugateNat_ne_zero {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : IsMonomialPolyhedronMatrix B) (hdet : 0 < B.det) :
    ((monomialAdjugateNat B).map (Nat.cast : ℕ → ℤ)).det ≠ 0 := by
  rw [det_monomialAdjugateNat hB hdet]
  exact (pow_pos hdet (n - 1)).ne'

/-- Multiplying $L(E)$ by $\Delta(E)$ clears all denominators to yield $\Lambda(E)$
(Eq. (4.17)). -/
theorem monomialDeckSum_mul_monomialDelta {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : IsMonomialPolyhedronMatrix B) (hdet : 0 < B.det)
    {E : EuclideanSpace ℂ (Fin n)}
    (hden : ∀ γ : monomialDeckSubgroup (monomialAdjugateNat B), ∀ j : Fin n,
      1 - conj (γ.1 j : ℂ) * E j ≠ 0) :
    monomialDeckSum B E * monomialDelta B E = monomialLambda B E := by
  have hfin : Finite (monomialDeckSubgroup (monomialAdjugateNat B)) :=
    finite_monomialDeckSubgroup (det_monomialAdjugateNat_ne_zero hB hdet)
  let _ := Fintype.ofFinite (monomialDeckSubgroup (monomialAdjugateNat B))
  rw [monomialDeckSum_def, monomialDelta_def, monomialLambda_def, tsum_fintype, tsum_fintype,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  set x : ℂ := conj (γ.1 j : ℂ) * E j
  have h1x : 1 - x ≠ 0 := hden γ j
  have hd_pos : 1 ≤ B.det.natAbs := Int.natAbs_pos.mpr hdet.ne'
  have hd_eq : (B.det.natAbs : ℤ) = B.det := Int.natAbs_of_nonneg hdet.le
  have hxpow : x ^ B.det.natAbs = E j ^ B.det.natAbs := by
    dsimp only [x]
    rw [mul_pow, ← map_pow, pow_natAbs_det_eq_one_of_mem_monomialDeckSubgroup hB hdet j γ.2,
      map_one, one_mul]
  have hgeom : (∑ i ∈ Finset.range B.det.natAbs, x ^ i) * (1 - x) = 1 - E j ^ B.det.natAbs := by
    rw [← hxpow, geom_sum_mul_neg]
  have hsq : (1 - E j ^ B.det.natAbs) ^ 2 =
      (1 - x) ^ 2 * ∑ r ∈ Finset.Icc (0 : ℤ) (2 * B.det - 2),
        (triangleWeight B.det r : ℂ) * x ^ r := by
    rw [← hgeom, mul_pow, mul_comm, geom_sum_sq_eq_sum_triangleWeight hd_pos x, hd_eq]
  rw [hsq]
  have h1x2 : (1 - x) ^ 2 ≠ 0 := pow_ne_zero 2 h1x
  field_simp [h1x2]

/-- **Character orthogonality characterization** (Eq. (4.23) $\iff$ Eq. (4.24)): an integer
row vector $\theta \in \mathbb{Z}^n$ satisfies $\gamma^\theta = 1$ for every $\gamma \in \Gamma$ if
and only if $\theta = m A$ for some $m \in \mathbb{Z}^n$. -/
theorem forall_deck_vecZPow_eq_one_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hdet : (A.map (Nat.cast : ℕ → ℤ)).det ≠ 0) (θ : Fin n → ℤ) :
    (∀ γ : monomialDeckSubgroup A, (∏ k : Fin n, (γ.1 k : ℂ) ^ θ k) = 1) ↔
      ∃ m : Fin n → ℤ, ∀ k : Fin n, θ k = ∑ j : Fin n, m j * (A j k : ℤ) := by
  let AQ : Matrix (Fin n) (Fin n) ℚ := A.map (Nat.cast : ℕ → ℚ)
  have hAQ_unit : IsUnit AQ.det := isUnit_iff_ne_zero.mpr (det_cast_ne_zero_of_int hdet)
  refine ⟨fun hγ ↦ ?_, fun ⟨m, hm⟩ γ ↦ ?_⟩
  · have hex_int : ∀ i : Fin n, ∃ mi : ℤ, ∑ k : Fin n, (θ k : ℚ) * AQ⁻¹ k i = (mi : ℚ) := by
      intro i
      let ei : Fin n → ℤ := Pi.single i 1
      have h1 := hγ (deckExpElem hdet ei)
      have hcoord : ∀ k : Fin n, ((deckExpElem hdet ei).1 k : ℂ) ^ θ k =
          Complex.exp (((2 * Real.pi * (θ k : ℝ) * ((AQ⁻¹ k i : ℚ) : ℝ)) : ℝ) * Complex.I) := by
        intro k
        rw [deckExpElem_apply, Circle.coe_exp, ← Complex.exp_int_mul]
        congr 1
        have hsum_i : (∑ m : Fin n, ((AQ⁻¹ k m : ℚ) : ℝ) * (ei m : ℝ)) =
            ((AQ⁻¹ k i : ℚ) : ℝ) := by
          rw [Finset.sum_eq_single i]
          · simp [ei]
          · intro m _ hmi; simp [ei, Pi.single_eq_of_ne hmi]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        rw [hsum_i]; push_cast; ring
      simp_rw [hcoord, ← Complex.exp_sum] at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨mi, hmi⟩ := h1
      have hsum_eq : (∑ k : Fin n,
          (((2 * Real.pi * (θ k : ℝ) * ((AQ⁻¹ k i : ℚ) : ℝ)) : ℝ) : ℂ) * Complex.I) =
          (((∑ k : Fin n, (θ k : ℝ) * ((AQ⁻¹ k i : ℚ) : ℝ)) : ℝ) : ℂ) *
            (2 * Real.pi * Complex.I) := by
        push_cast; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsum_eq] at hmi
      have hreal : (∑ k : Fin n, (θ k : ℝ) * ((AQ⁻¹ k i : ℚ) : ℝ)) = (mi : ℝ) := by
        have hc := mul_right_cancel₀ two_pi_I_ne_zero hmi
        exact Complex.ofReal_injective (by simpa using hc)
      refine ⟨mi, ?_⟩
      exact_mod_cast hreal
    choose m hm using hex_int
    refine ⟨m, fun k ↦ ?_⟩
    have hq : (∑ j : Fin n, (m j : ℚ) * (A j k : ℚ)) = (θ k : ℚ) := by
      calc (∑ j : Fin n, (m j : ℚ) * (A j k : ℚ))
          = ∑ j : Fin n, (m j : ℚ) * AQ j k := rfl
        _ = ∑ j : Fin n, (∑ r : Fin n, (θ r : ℚ) * AQ⁻¹ r j) * AQ j k :=
              Finset.sum_congr rfl fun j _ ↦ by rw [hm j]
        _ = ∑ r : Fin n, (θ r : ℚ) * ∑ j : Fin n, AQ⁻¹ r j * AQ j k := by
              simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ r : Fin n, (θ r : ℚ) * (AQ⁻¹ * AQ) r k := rfl
        _ = ∑ r : Fin n, (θ r : ℚ) * (1 : Matrix (Fin n) (Fin n) ℚ) r k := by
              rw [Matrix.nonsing_inv_mul AQ hAQ_unit]
        _ = (θ k : ℚ) := by
              rw [Finset.sum_eq_single k]
              · simp
              · intro r _ hrk; simp [hrk]
              · intro hk; exact (hk (Finset.mem_univ k)).elim
    exact_mod_cast hq.symm
  · have hmem := mem_monomialDeckSubgroup_iff.mp γ.2
    have hrow : ∀ j : Fin n, (∏ k : Fin n, (γ.1 k : ℂ) ^ A j k) = 1 := fun j ↦ by
      have hj := congrArg (fun v : EuclideanSpace ℂ (Fin n) ↦ v j) hmem
      simpa [monomialMap_apply, circleToEuclidean_apply, onesEuclidean_apply] using hj
    have hne : ∀ k : Fin n, (γ.1 k : ℂ) ≠ 0 := fun k ↦ Circle.coe_ne_zero (γ.1 k)
    have hprod_sum : ∀ k : Fin n, (γ.1 k : ℂ) ^ θ k =
        ∏ j : Fin n, ((γ.1 k : ℂ) ^ A j k) ^ m j := fun k ↦ by
      rw [hm k]
      have hpow : ∀ s : Finset (Fin n),
          (γ.1 k : ℂ) ^ (∑ j ∈ s, m j * (A j k : ℤ)) =
            ∏ j ∈ s, ((γ.1 k : ℂ) ^ A j k) ^ m j := fun s ↦ by
        induction s using Finset.cons_induction with
        | empty => simp
        | cons j s _ ih =>
            rw [Finset.sum_cons, Finset.prod_cons, zpow_add₀ (hne k), ih, ← zpow_natCast,
              ← zpow_mul, mul_comm (A j k : ℤ) (m j)]
      exact hpow Finset.univ
    simp_rw [hprod_sum]
    rw [Finset.prod_comm]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    have hzp := Finset.prod_zpow (fun k : Fin n ↦ (γ.1 k : ℂ) ^ A j k) Finset.univ (m j)
    rw [hzp, hrow j, one_zpow]

private lemma sum_conj_deck_zpow_eq_zero_of_not_rowMul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hdet : (A.map (Nat.cast : ℕ → ℤ)).det ≠ 0) [Fintype (monomialDeckSubgroup A)]
    {θ : Fin n → ℤ}
    (hnot : ¬ ∃ m : Fin n → ℤ, ∀ k : Fin n, θ k = ∑ j : Fin n, m j * (A j k : ℤ)) :
    (∑ γ : monomialDeckSubgroup A, ∏ k : Fin n, (conj (γ.1 k : ℂ)) ^ θ k) = 0 := by
  have hex : ∃ α : monomialDeckSubgroup A, (∏ k : Fin n, (α.1 k : ℂ) ^ θ k) ≠ 1 := by
    by_contra hall
    push Not at hall
    exact hnot ((forall_deck_vecZPow_eq_one_iff hdet θ).mp hall)
  obtain ⟨α, hα⟩ := hex
  set c : ℂ := ∏ k : Fin n, (conj (α.1 k : ℂ)) ^ θ k
  have hc_ne : c ≠ 1 := by
    intro hc1
    apply hα
    have hconj : conj c = 1 := by rw [hc1, map_one]
    dsimp only [c] at hconj
    rw [map_prod] at hconj
    simpa only [map_zpow₀, Complex.conj_conj] using hconj
  set S : ℂ := ∑ γ : monomialDeckSubgroup A, ∏ k : Fin n, (conj (γ.1 k : ℂ)) ^ θ k
  have hshift : c * S = S := by
    calc c * S
        = ∑ γ : monomialDeckSubgroup A,
            (∏ k : Fin n, (conj (α.1 k : ℂ)) ^ θ k) *
              (∏ k : Fin n, (conj (γ.1 k : ℂ)) ^ θ k) := Finset.mul_sum _ _ _
      _ = ∑ γ : monomialDeckSubgroup A,
            ∏ k : Fin n, (conj (((α * γ).1 k : Circle) : ℂ)) ^ θ k := by
            refine Finset.sum_congr rfl fun γ _ ↦ ?_
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun k _ ↦ ?_
            rw [Subgroup.coe_mul, Pi.mul_apply, Circle.coe_mul, map_mul, mul_zpow]
      _ = S := Equiv.sum_comp (Equiv.mulLeft α)
            (fun γ : monomialDeckSubgroup A ↦ ∏ k : Fin n, (conj (γ.1 k : ℂ)) ^ θ k)
  have hmul0 : (c - 1) * S = 0 := by rw [sub_mul, one_mul, hshift, sub_self]
  exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hc_ne)

private lemma sum_conj_deck_zpow_of_rowMul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hdet : (A.map (Nat.cast : ℕ → ℤ)).det ≠ 0) [Fintype (monomialDeckSubgroup A)]
    (m : Fin n → ℤ) :
    (∑ γ : monomialDeckSubgroup A,
        ∏ k : Fin n, (conj (γ.1 k : ℂ)) ^ (∑ j : Fin n, m j * (A j k : ℤ))) =
      ((A.map (Nat.cast : ℕ → ℤ)).det.natAbs : ℂ) := by
  have hall := (forall_deck_vecZPow_eq_one_iff hdet
    (fun k ↦ ∑ j : Fin n, m j * (A j k : ℤ))).mpr ⟨m, fun _ ↦ rfl⟩
  have hterm : ∀ γ : monomialDeckSubgroup A,
      (∏ k : Fin n, (conj (γ.1 k : ℂ)) ^ (∑ j : Fin n, m j * (A j k : ℤ))) = 1 := fun γ ↦ by
    have h1 := congrArg conj (hall γ)
    rw [map_one, map_prod] at h1
    simpa only [map_zpow₀] using h1
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [← Nat.card_eq_fintype_card, natCard_monomialDeckSubgroup hdet]

/-- Multi-index composition law $(E^A)^m = E^{m A}$ on the algebraic torus $(\mathbb{C}^*)^n$. -/
theorem vecZPow_monomialMap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    {E : EuclideanSpace ℂ (Fin n)} (hE : E ∈ complexTorus n) (m : Fin n → ℤ) :
    vecZPow (monomialMap A E) m = vecZPow E (fun k ↦ ∑ j : Fin n, m j * (A j k : ℤ)) := by
  rw [mem_complexTorus_iff] at hE
  rw [vecZPow_def, vecZPow_def]
  have hprod_j : ∀ j : Fin n, (monomialMap A E j) ^ m j =
      ∏ k : Fin n, (E k ^ A j k) ^ m j := fun j ↦ by
    rw [monomialMap_apply, Finset.prod_zpow]
  simp_rw [hprod_j]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hpow : ∀ s : Finset (Fin n),
      (∏ j ∈ s, (E k ^ A j k) ^ m j) = E k ^ (∑ j ∈ s, m j * (A j k : ℤ)) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons j s _ ih =>
        rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ (hE k), ← zpow_natCast, ← zpow_mul,
          mul_comm (A j k : ℤ) (m j)]
  exact hpow Finset.univ

/-- Polynomial expansion of $\Lambda(E)$ in terms of $t = \phi_A(E)$ (Eq. (4.29)),
valid for every $E \in (\mathbb{C}^*)^n$. -/
theorem monomialLambda_eq_det_mul_tsum {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : IsMonomialPolyhedronMatrix B) (hdet : 0 < B.det)
    {E : EuclideanSpace ℂ (Fin n)} (hE : E ∈ complexTorus n) :
    monomialLambda B E = ((B.det : ℂ) ^ (n - 1)) *
      ∑' m : Fin n → ℤ,
        (∏ j : Fin n, (triangleWeight B.det (∑ k : Fin n, m k * Matrix.adjugate B k j - 1) : ℂ)) *
          vecZPow (monomialMap (monomialAdjugateNat B) E) m := by
  set A := monomialAdjugateNat B
  have hdetA : (A.map (Nat.cast : ℕ → ℤ)).det ≠ 0 := det_monomialAdjugateNat_ne_zero hB hdet
  have hdetA_val : ((A.map (Nat.cast : ℕ → ℤ)).det.natAbs : ℂ) = (B.det : ℂ) ^ (n - 1) := by
    rw [det_monomialAdjugateNat hB hdet]
    have habs : ((B.det ^ (n - 1)).natAbs : ℤ) = B.det ^ (n - 1) :=
      Int.natAbs_of_nonneg (pow_nonneg hdet.le _)
    have hC := congrArg (Int.cast : ℤ → ℂ) habs
    simpa only [Int.cast_natCast, Int.cast_pow] using hC
  have hA_cast : ∀ k j : Fin n, (A k j : ℤ) = Matrix.adjugate B k j := fun k j ↦
    congr_fun (congr_fun (map_natCast_monomialAdjugateNat hB hdet) k) j
  have hfin : Finite (monomialDeckSubgroup A) := finite_monomialDeckSubgroup hdetA
  let _ := Fintype.ofFinite (monomialDeckSubgroup A)
  let boxθ : Finset (Fin n → ℤ) :=
    Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (1 : ℤ) (2 * B.det - 1)
  have hLambda_box : monomialLambda B E = ∑ θ ∈ boxθ,
      (∑ γ : monomialDeckSubgroup A, ∏ k : Fin n, (conj (γ.1 k : ℂ)) ^ θ k) *
        (∏ j : Fin n, (triangleWeight B.det (θ j - 1) : ℂ)) * vecZPow E θ := by
    rw [monomialLambda_def, tsum_fintype]
    have hinner : ∀ γ : monomialDeckSubgroup A,
        (∏ j : Fin n, (conj (γ.1 j : ℂ) * E j *
          ∑ r ∈ Finset.Icc (0 : ℤ) (2 * B.det - 2),
            (triangleWeight B.det r : ℂ) * (conj (γ.1 j : ℂ) * E j) ^ r)) =
        ∑ θ ∈ boxθ, (∏ k : Fin n, (conj (γ.1 k : ℂ)) ^ θ k) *
          (∏ j : Fin n, (triangleWeight B.det (θ j - 1) : ℂ)) * vecZPow E θ := by
      intro γ
      have hfac : ∀ j : Fin n, (conj (γ.1 j : ℂ) * E j *
          ∑ r ∈ Finset.Icc (0 : ℤ) (2 * B.det - 2),
            (triangleWeight B.det r : ℂ) * (conj (γ.1 j : ℂ) * E j) ^ r) =
          ∑ t ∈ Finset.Icc (1 : ℤ) (2 * B.det - 1),
            (conj (γ.1 j : ℂ)) ^ t * (triangleWeight B.det (t - 1) : ℂ) * E j ^ t := by
        intro j
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun r _ ↦ r + 1) ?_ ?_ ?_ ?_
        · intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
        · intro r₁ _ r₂ _ h; omega
        · intro t ht; refine ⟨t - 1, ?_, by ring⟩; rw [Finset.mem_Icc] at ht ⊢; omega
        · intro r _
          have hx_ne : conj (γ.1 j : ℂ) * E j ≠ 0 :=
            mul_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr (Circle.coe_ne_zero (γ.1 j)))
              (mem_complexTorus_iff.mp hE j)
          rw [show r + 1 - 1 = r by ring, ← mul_left_comm, ← zpow_one_add₀ hx_ne,
            add_comm (1 : ℤ) r, mul_zpow]
          ring
      rw [Finset.prod_congr rfl fun j _ ↦ hfac j, Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun θ _ ↦ ?_
      rw [vecZPow_def, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]
  let rowMul : (Fin n → ℤ) → (Fin n → ℤ) := fun m k ↦ ∑ j : Fin n, m j * (A j k : ℤ)
  have hrowMul_eq : ∀ (m : Fin n → ℤ) (j : Fin n),
      rowMul m j = ∑ k : Fin n, m k * Matrix.adjugate B k j := fun m j ↦
    Finset.sum_congr rfl fun k _ ↦ by rw [hA_cast k j]
  have hrowMul_inj : Function.Injective rowMul := by
    intro m₁ m₂ hm
    let AQ : Matrix (Fin n) (Fin n) ℚ := A.map (Nat.cast : ℕ → ℚ)
    have hAQ_unit : IsUnit AQ.det := isUnit_iff_ne_zero.mpr (det_cast_ne_zero_of_int hdetA)
    have hq : ∀ j : Fin n, (m₁ j : ℚ) = (m₂ j : ℚ) := by
      have hv : (fun j ↦ (m₁ j : ℚ)) ᵥ* AQ = (fun j ↦ (m₂ j : ℚ)) ᵥ* AQ := by
        ext k
        simpa [Matrix.vecMul, dotProduct, AQ, rowMul] using
          congrArg (Int.cast : ℤ → ℚ) (congr_fun hm k)
      have h1 : ((fun j ↦ (m₁ j : ℚ)) ᵥ* AQ) ᵥ* AQ⁻¹ = ((fun j ↦ (m₂ j : ℚ)) ᵥ* AQ) ᵥ* AQ⁻¹ :=
        congrArg (· ᵥ* AQ⁻¹) hv
      rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv AQ hAQ_unit,
        Matrix.vecMul_one, Matrix.vecMul_one] at h1
      exact congr_fun h1
    ext j; exact_mod_cast hq j
  let shift : (Fin n → ℤ) ≃ (Fin n → ℤ) :=
    Equiv.addRight (fun k ↦ 2 * (∑ i : Fin n, (matrixNegPart B i k : ℤ)) - 1)
  have hshift_coeff : ∀ m : Fin n → ℤ,
      (∏ j : Fin n, triangleWeight B.det (∑ k : Fin n, m k * Matrix.adjugate B k j - 1)) =
        monomialKernelCoeff B (shift m) := fun m ↦ by
    rw [monomialKernelCoeff_def]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [shift, Equiv.coe_addRight, Pi.add_apply]; ring
  have hsupp_fin : (Function.support fun m : Fin n → ℤ ↦
      (∏ j : Fin n, (triangleWeight B.det (∑ k : Fin n, m k * Matrix.adjugate B k j - 1) : ℂ)) *
        vecZPow (monomialMap A E) m).Finite := by
    have hν_fin : (Function.support fun ν : Fin n → ℤ ↦ monomialKernelCoeff B ν).Finite := by
      let boxInt := Fintype.piFinset (fun j : Fin n ↦
        Finset.Icc (-1 + monomialSupportBound B j)
          (2 * (∑ k : Fin n, (matrixAbs B k j : ℤ)) - 1 - monomialSupportBound B j))
      refine boxInt.finite_toSet.subset fun ν hν ↦ ?_
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro j
      exact Finset.mem_Icc.mpr (bounds_of_monomialKernelCoeff_ne_zero hdet hν j)
    refine (hν_fin.preimage shift.injective.injOn).subset fun m hm ↦ ?_
    simp only [Function.mem_support, ne_eq, mem_preimage] at hm ⊢
    intro h0
    apply hm
    have hprod0 : (∏ j : Fin n,
        (triangleWeight B.det (∑ k : Fin n, m k * Matrix.adjugate B k j - 1) : ℂ)) = 0 := by
      rw [← Int.cast_prod, hshift_coeff m, h0, Int.cast_zero]
    rw [hprod0, zero_mul]
  let suppM : Finset (Fin n → ℤ) := hsupp_fin.toFinset
  have htsum_eq : (∑' m : Fin n → ℤ,
      (∏ j : Fin n, (triangleWeight B.det (∑ k : Fin n, m k * Matrix.adjugate B k j - 1) : ℂ)) *
        vecZPow (monomialMap A E) m) =
      ∑ m ∈ suppM,
        (∏ j : Fin n, (triangleWeight B.det (∑ k : Fin n, m k * Matrix.adjugate B k j - 1) : ℂ)) *
          vecZPow (monomialMap A E) m :=
    tsum_eq_sum fun m hm ↦ by
      by_contra hne
      exact hm (hsupp_fin.mem_toFinset.mpr hne)
  rw [hLambda_box, htsum_eq, Finset.mul_sum]
  have hmem_box : ∀ m ∈ suppM, rowMul m ∈ boxθ := by
    intro m hm
    have hne : (∏ j : Fin n,
        (triangleWeight B.det (∑ k : Fin n, m k * Matrix.adjugate B k j - 1) : ℂ)) *
          vecZPow (monomialMap A E) m ≠ 0 := hsupp_fin.mem_toFinset.mp hm
    have hprod_ne : (∏ j : Fin n,
        (triangleWeight B.det (∑ k : Fin n, m k * Matrix.adjugate B k j - 1) : ℂ)) ≠ 0 :=
      left_ne_zero_of_mul hne
    rw [Fintype.mem_piFinset]
    intro j
    have hj_ne : triangleWeight B.det (∑ k : Fin n, m k * Matrix.adjugate B k j - 1) ≠ 0 := by
      have hc := Finset.prod_ne_zero_iff.mp hprod_ne j (Finset.mem_univ j)
      exact_mod_cast hc
    have hrange : 0 ≤ ∑ k : Fin n, m k * Matrix.adjugate B k j - 1 ∧
        ∑ k : Fin n, m k * Matrix.adjugate B k j - 1 ≤ 2 * B.det - 2 := by
      by_contra hnot
      exact hj_ne (triangleWeight_eq_zero_of_not_mem hnot)
    rw [Finset.mem_Icc, hrowMul_eq m j]; omega
  symm
  refine Finset.sum_bij_ne_zero (fun m _ _ ↦ rowMul m) ?_ ?_ ?_ ?_
  · intro m hm _
    exact hmem_box m hm
  · intro m₁ _ _ m₂ _ _ h
    exact hrowMul_inj h
  · intro θ _ hθ_ne
    have hsum_ne : (∑ γ : monomialDeckSubgroup A, ∏ k : Fin n, (conj (γ.1 k : ℂ)) ^ θ k) ≠ 0 :=
      left_ne_zero_of_mul (left_ne_zero_of_mul hθ_ne)
    have hex : ∃ m : Fin n → ℤ, ∀ k : Fin n, θ k = rowMul m k := by
      by_contra hnot
      exact hsum_ne (sum_conj_deck_zpow_eq_zero_of_not_rowMul hdetA hnot)
    obtain ⟨m, hm_eq⟩ := hex
    have hθ_eq : rowMul m = θ := funext fun k ↦ (hm_eq k).symm
    have hprod_ne : (∏ j : Fin n, (triangleWeight B.det (θ j - 1) : ℂ)) * vecZPow E θ ≠ 0 := by
      intro h0
      apply hθ_ne
      rw [mul_assoc, h0, mul_zero]
    have hterm_ne : (∏ j : Fin n,
        (triangleWeight B.det (∑ k : Fin n, m k * Matrix.adjugate B k j - 1) : ℂ)) *
          vecZPow (monomialMap A E) m ≠ 0 := by
      rw [vecZPow_monomialMap A hE m]
      have hrm : ∀ j : Fin n, ∑ k : Fin n, m k * Matrix.adjugate B k j = θ j := fun j ↦
        (hrowMul_eq m j).symm.trans (hm_eq j).symm
      simp_rw [hrm]
      have hrm' : (fun k ↦ ∑ j : Fin n, m j * (A j k : ℤ)) = θ := hθ_eq
      rwa [hrm']
    refine ⟨m, hsupp_fin.mem_toFinset.mpr hterm_ne,
      mul_ne_zero (pow_ne_zero _ (Int.cast_ne_zero.mpr hdet.ne')) hterm_ne, hθ_eq⟩
  · intro m _ _
    rw [vecZPow_monomialMap A hE m]
    have hsum_eq := sum_conj_deck_zpow_of_rowMul hdetA m
    rw [hdetA_val] at hsum_eq
    change (B.det : ℂ) ^ (n - 1) *
      ((∏ j : Fin n, (triangleWeight B.det (∑ k : Fin n, m k * Matrix.adjugate B k j - 1) : ℂ)) *
        vecZPow E (rowMul m)) = _
    rw [hsum_eq, mul_assoc]
    congr 1; congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [hrowMul_eq m j]

/-- Exact evaluation $\Delta(E) = \prod_{j=1}^n (1 - t^{b^j})^2$ for $t = \phi_A(E)$
(Eq. (4.30)). -/
theorem monomialDelta_eq_prod_zpow {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : IsMonomialPolyhedronMatrix B) (hdet : 0 < B.det)
    {E : EuclideanSpace ℂ (Fin n)} (hE : E ∈ complexTorus n) :
    monomialDelta B E =
      ∏ j : Fin n, (1 - vecZPow (monomialMap (monomialAdjugateNat B) E) (B j)) ^ 2 := by
  rw [monomialDelta_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  congr 2
  rw [vecZPow_monomialMap (monomialAdjugateNat B) hE (B j), vecZPow_def]
  have hA_cast : ∀ k ℓ : Fin n, (monomialAdjugateNat B k ℓ : ℤ) = Matrix.adjugate B k ℓ :=
    fun k ℓ ↦ congr_fun (congr_fun (map_natCast_monomialAdjugateNat hB hdet) k) ℓ
  have hmul : ∀ ℓ : Fin n, (∑ k : Fin n, B j k * (monomialAdjugateNat B k ℓ : ℤ)) =
      if j = ℓ then B.det else 0 := fun ℓ ↦ by
    simp_rw [hA_cast]
    simpa [Matrix.mul_apply, Matrix.one_apply] using
      congr_fun (congr_fun (Matrix.mul_adjugate B) j) ℓ
  simp_rw [hmul]
  rw [Finset.prod_eq_single j]
  · simp [← zpow_natCast, Int.natAbs_of_nonneg hdet.le]
  · intro ℓ _ hℓj; simp [Ne.symm hℓj]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- Exact polynomial-ratio reduction of the deck-averaged sum (Eqs. (4.10), (4.31), (2.9)). -/
theorem monomialDeckSum_eq_rational {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : IsMonomialPolyhedronMatrix B) (hdet : 0 < B.det)
    {E : EuclideanSpace ℂ (Fin n)} (hE_torus : E ∈ complexTorus n)
    (hden_E : ∀ γ : monomialDeckSubgroup (monomialAdjugateNat B), ∀ j : Fin n,
      1 - conj (γ.1 j : ℂ) * E j ≠ 0)
    (hden_t : MvPolynomial.aeval (monomialMap (monomialAdjugateNat B) E)
      (monomialDenominatorPoly B) ≠ 0) :
    vecZPow (monomialMap (monomialAdjugateNat B) E) (fun _ ↦ (-1 : ℤ)) /
        ((Real.pi : ℂ) ^ n * ((B.det : ℂ) ^ (n - 1)) ^ 2) * monomialDeckSum B E =
      (1 / ((Real.pi : ℂ) ^ n * (B.det : ℂ) ^ (n - 1))) *
        (MvPolynomial.aeval (monomialMap (monomialAdjugateNat B) E) (monomialNumeratorPoly B) /
          MvPolynomial.aeval (monomialMap (monomialAdjugateNat B) E)
            (monomialDenominatorPoly B)) := by
  set t := monomialMap (monomialAdjugateNat B) E
  have ht_torus : ∀ k : Fin n, t k ≠ 0 :=
    mem_complexTorus_iff.mp (mapsTo_monomialMap_complexTorus _ hE_torus)
  set mult : ℂ := vecZPow t (fun k ↦ 2 * ∑ i : Fin n, (matrixNegPart B i k : ℤ))
  have hmult_Delta : mult * monomialDelta B E =
      MvPolynomial.aeval t (monomialDenominatorPoly B) := by
    rw [monomialDelta_eq_prod_zpow hB hdet hE_torus, aeval_monomialDenominatorPoly]
    have hmult_prod : mult = ∏ j : Fin n, (vecPow t (matrixNegPart B j)) ^ 2 := by
      dsimp only [mult]
      rw [vecZPow_def]
      have hrhs : (∏ j : Fin n, (vecPow t (matrixNegPart B j)) ^ 2) =
          ∏ k : Fin n, ∏ i : Fin n, (t k ^ matrixNegPart B i k) ^ 2 := by
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [vecPow_def, Finset.prod_pow]
      rw [hrhs]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hsum : ∀ s : Finset (Fin n),
          t k ^ (2 * ∑ i ∈ s, (matrixNegPart B i k : ℤ)) =
            ∏ i ∈ s, (t k ^ matrixNegPart B i k) ^ 2 := fun s ↦ by
        induction s using Finset.cons_induction with
        | empty => simp
        | cons i s _ ih =>
            rw [Finset.sum_cons, mul_add, zpow_add₀ (ht_torus k), ih, Finset.prod_cons,
              ← zpow_natCast, ← zpow_natCast, ← zpow_mul]
            congr 2; push_cast; ring
      exact hsum Finset.univ
    rw [hmult_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← mul_pow, mul_sub, mul_one]
    congr 1; congr 1
    rw [← vecZPow_natCast, ← vecZPow_add ht_torus]
    have hexp : (fun k : Fin n ↦ (matrixNegPart B j k : ℤ)) + B j =
        fun k : Fin n ↦ (matrixPosPart B j k : ℤ) := by
      ext k
      have hsub := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ ↦ M j k)
        (matrixPosPart_sub_matrixNegPart B)
      simp only [Matrix.sub_apply, Matrix.map_apply] at hsub
      change (matrixNegPart B j k : ℤ) + B j k = (matrixPosPart B j k : ℤ)
      linarith
    rw [hexp, vecZPow_natCast]
  have hmult_Lambda : mult * vecZPow t (fun _ ↦ (-1 : ℤ)) * monomialLambda B E =
      (B.det : ℂ) ^ (n - 1) * MvPolynomial.aeval t (monomialNumeratorPoly B) := by
    rw [monomialLambda_eq_det_mul_tsum hB hdet hE_torus, ← tsum_monomialKernelCoeff_int hdet t]
    let shift : (Fin n → ℤ) ≃ (Fin n → ℤ) :=
      Equiv.addRight (fun k ↦ 2 * (∑ i : Fin n, (matrixNegPart B i k : ℤ)) - 1)
    have hreidx : (∑' ν : Fin n → ℤ, (monomialKernelCoeff B ν : ℂ) * vecZPow t ν) =
        ∑' m : Fin n → ℤ, (monomialKernelCoeff B (shift m) : ℂ) * vecZPow t (shift m) :=
      (shift.tsum_eq fun ν ↦ (monomialKernelCoeff B ν : ℂ) * vecZPow t ν).symm
    rw [hreidx, show mult * vecZPow t (fun _ ↦ (-1 : ℤ)) * ((B.det : ℂ) ^ (n - 1) *
        ∑' m : Fin n → ℤ,
          (∏ j : Fin n, (triangleWeight B.det (∑ k : Fin n, m k * Matrix.adjugate B k j - 1) : ℂ)) *
            vecZPow t m) =
        (B.det : ℂ) ^ (n - 1) * ∑' m : Fin n → ℤ,
          (mult * vecZPow t (fun _ ↦ (-1 : ℤ))) *
            ((∏ j : Fin n,
                (triangleWeight B.det (∑ k : Fin n, m k * Matrix.adjugate B k j - 1) : ℂ)) *
              vecZPow t m) by rw [tsum_mul_left]; ring]
    congr 1
    refine tsum_congr fun m ↦ ?_
    have hcoeff : (∏ j : Fin n,
        (triangleWeight B.det (∑ k : Fin n, m k * Matrix.adjugate B k j - 1) : ℂ)) =
        (monomialKernelCoeff B (shift m) : ℂ) := by
      rw [monomialKernelCoeff_def, Int.cast_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      congr 2; congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [shift, Equiv.coe_addRight, Pi.add_apply]; ring
    have hpow : mult * vecZPow t (fun _ ↦ (-1 : ℤ)) * vecZPow t m = vecZPow t (shift m) := by
      dsimp only [mult]
      rw [← vecZPow_add ht_torus, ← vecZPow_add ht_torus]
      congr 1; ext k
      simp only [shift, Equiv.coe_addRight, Pi.add_apply]; ring
    rw [hcoeff, ← hpow]; ring
  have hLD := monomialDeckSum_mul_monomialDelta hB hdet hden_E
  have hpi_ne : (Real.pi : ℂ) ^ n ≠ 0 := pow_ne_zero n (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hdet_ne : (B.det : ℂ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (Int.cast_ne_zero.mpr hdet.ne')
  have hkey : vecZPow t (fun _ ↦ (-1 : ℤ)) * monomialDeckSum B E *
      MvPolynomial.aeval t (monomialDenominatorPoly B) =
      (B.det : ℂ) ^ (n - 1) * MvPolynomial.aeval t (monomialNumeratorPoly B) := by
    calc vecZPow t (fun _ ↦ (-1 : ℤ)) * monomialDeckSum B E *
            MvPolynomial.aeval t (monomialDenominatorPoly B)
        = vecZPow t (fun _ ↦ (-1 : ℤ)) * monomialDeckSum B E * (mult * monomialDelta B E) := by
            rw [hmult_Delta]
      _ = mult * vecZPow t (fun _ ↦ (-1 : ℤ)) * (monomialDeckSum B E * monomialDelta B E) := by
            ring
      _ = mult * vecZPow t (fun _ ↦ (-1 : ℤ)) * monomialLambda B E := by rw [hLD]
      _ = (B.det : ℂ) ^ (n - 1) * MvPolynomial.aeval t (monomialNumeratorPoly B) := hmult_Lambda
  field_simp [hpi_ne, hdet_ne, hden_t]
  linear_combination hkey

/-- Exact evaluation of the numerator polynomial at the all-ones vector:
$N_B(1, \dots, 1) = (\det B)^{n + 1}$. -/
theorem aeval_ones_monomialNumeratorPoly {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : IsMonomialPolyhedronMatrix B) (hdet : 0 < B.det) :
    MvPolynomial.aeval (fun _ : Fin n ↦ (1 : ℂ)) (monomialNumeratorPoly B) =
      (B.det : ℂ) ^ (n + 1) := by
  set A := monomialAdjugateNat B
  have hdetA : (A.map (Nat.cast : ℕ → ℤ)).det ≠ 0 := det_monomialAdjugateNat_ne_zero hB hdet
  have hfin : Finite (monomialDeckSubgroup A) := finite_monomialDeckSubgroup hdetA
  let _ := Fintype.ofFinite (monomialDeckSubgroup A)
  have hones_torus : onesEuclidean n ∈ complexTorus n :=
    mem_complexTorus_iff.mpr fun _ ↦ by simp
  have hLambda_ones : monomialLambda B (onesEuclidean n) = (B.det : ℂ) ^ (2 * n) := by
    rw [monomialLambda_def, tsum_fintype]
    have hd_pos : 1 ≤ B.det.natAbs := Int.natAbs_pos.mpr hdet.ne'
    have hd_eq : (B.det.natAbs : ℤ) = B.det := Int.natAbs_of_nonneg hdet.le
    have hd_C : ((B.det.natAbs : ℕ) : ℂ) = (B.det : ℂ) := by
      have hC := congrArg (Int.cast : ℤ → ℂ) hd_eq
      simpa only [Int.cast_natCast] using hC
    rw [Finset.sum_eq_single (1 : monomialDeckSubgroup A)]
    · have hfac : ∀ j : Fin n, (conj (((1 : monomialDeckSubgroup A).1 j : Circle) : ℂ) *
          onesEuclidean n j * ∑ r ∈ Finset.Icc (0 : ℤ) (2 * B.det - 2),
            (triangleWeight B.det r : ℂ) *
              (conj (((1 : monomialDeckSubgroup A).1 j : Circle) : ℂ) *
                onesEuclidean n j) ^ r) = (B.det : ℂ) ^ 2 := fun j ↦ by
        simp only [Subgroup.coe_one, Pi.one_apply, Circle.coe_one, map_one, onesEuclidean_apply,
          mul_one, one_zpow]
        have hgeom := geom_sum_sq_eq_sum_triangleWeight hd_pos (1 : ℂ)
        rw [hd_eq] at hgeom
        simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
          one_zpow] at hgeom
        rw [one_mul, ← hgeom, hd_C]
      simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    · intro γ _ hγ1
      have hex : ∃ j : Fin n, conj (γ.1 j : ℂ) ≠ 1 := by
        by_contra hall; push Not at hall; apply hγ1
        ext j
        have hj := congrArg conj (hall j)
        rw [Complex.conj_conj, map_one] at hj
        exact hj
      obtain ⟨j, hj⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp only [onesEuclidean_apply, mul_one]
      have hgeom := geom_sum_sq_eq_sum_triangleWeight hd_pos (conj (γ.1 j : ℂ))
      rw [hd_eq] at hgeom
      rw [← hgeom]
      have hsum0 : (∑ i ∈ Finset.range B.det.natAbs, (conj (γ.1 j : ℂ)) ^ i) = 0 := by
        have hmul := geom_sum_mul (conj (γ.1 j : ℂ)) B.det.natAbs
        rw [← map_pow, pow_natAbs_det_eq_one_of_mem_monomialDeckSubgroup hB hdet j γ.2, map_one,
          sub_self] at hmul
        exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hj)
      rw [hsum0, sq, zero_mul, mul_zero]
    · intro h1; exact (h1 (Finset.mem_univ _)).elim
  have hLambda_rhs := monomialLambda_eq_det_mul_tsum hB hdet hones_torus
  rw [monomialMap_ones] at hLambda_rhs
  have htsum_ones : (∑' m : Fin n → ℤ,
      (∏ j : Fin n, (triangleWeight B.det (∑ k : Fin n, m k * Matrix.adjugate B k j - 1) : ℂ)) *
        vecZPow (onesEuclidean n) m) =
      MvPolynomial.aeval (fun _ : Fin n ↦ (1 : ℂ)) (monomialNumeratorPoly B) := by
    have h1 := tsum_monomialKernelCoeff_int hdet (onesEuclidean n)
    have haeval_eq : MvPolynomial.aeval (onesEuclidean n) (monomialNumeratorPoly B) =
        MvPolynomial.aeval (fun _ : Fin n ↦ (1 : ℂ)) (monomialNumeratorPoly B) := by
      congr 1; ext k; simp
    rw [haeval_eq] at h1
    rw [← h1]
    let shift : (Fin n → ℤ) ≃ (Fin n → ℤ) :=
      Equiv.addRight (fun k ↦ 2 * (∑ i : Fin n, (matrixNegPart B i k : ℤ)) - 1)
    have hreidx : (∑' ν : Fin n → ℤ,
        (monomialKernelCoeff B ν : ℂ) * vecZPow (onesEuclidean n) ν) =
        ∑' m : Fin n → ℤ,
          (monomialKernelCoeff B (shift m) : ℂ) * vecZPow (onesEuclidean n) (shift m) :=
      (shift.tsum_eq fun ν ↦
        (monomialKernelCoeff B ν : ℂ) * vecZPow (onesEuclidean n) ν).symm
    rw [hreidx]
    refine tsum_congr fun m ↦ ?_
    simp only [vecZPow_ones, mul_one, monomialKernelCoeff_def, Int.cast_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 2; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [shift, Equiv.coe_addRight, Pi.add_apply]; ring
  rw [hLambda_ones, htsum_ones] at hLambda_rhs
  cases n with
  | zero =>
      have hdet1 : B.det = 1 := Matrix.det_isEmpty
      simpa [hdet1] using hLambda_rhs.symm
  | succ m =>
      have hpow : (B.det : ℂ) ^ (2 * (m + 1)) = (B.det : ℂ) ^ m * (B.det : ℂ) ^ (m + 2) := by
        rw [← pow_add]; congr 1; omega
      have hdet_ne : (B.det : ℂ) ^ m ≠ 0 := pow_ne_zero m (Int.cast_ne_zero.mpr hdet.ne')
      apply mul_left_cancel₀ hdet_ne
      simpa [hpow] using hLambda_rhs.symm

end AlgebraicReduction

end Papers.arxiv_2308_05834
