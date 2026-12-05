module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: D. Efimov, M. Sydorov, K. Sysak,
"On maximality of some solvable and locally nilpotent subalgebras of the Lie algebra W_n(K)",
arXiv:2310.05243 (v1), https://arxiv.org/abs/2310.05243v1. Original paper copyright (c) 2023
D. Efimov, M. Sydorov, K. Sysak, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Algebra.Lie.LocallyNilpotent
public import Papers.arxiv_2310_05243.TriangularSubalgebras

/-!
# Local Nilpotency of $u_n$ and Upper-Triangular Linear Reduction

Local nilpotency of the triangular Lie subalgebra $u_n(R)$ over arbitrary commutative rings $R$,
abelianness and nilpotency in ranks $n \le 1$, non-nilpotency in ranks $n \ge 2$ over
characteristic-zero rings, and Lemma 3 reducing any proper Lie-subalgebra
extension $S \supsetneq u_n(K)$ to an upper-triangular linear derivation in $S \setminus u_n(K)$,
following Sections 1 and 2 of Efimov, Sydorov, and Sysak (`arXiv:2310.05243v1`).

## Main declarations

- **Local nilpotency and nilpotency dichotomy for $u_n$**:
  `Papers.arxiv_2310_05243.instIsLocallyNilpotentTriangularSubalgebra`,
  `Papers.arxiv_2310_05243.isLieAbelian_triangularSubalgebra_of_le_one`,
  `Papers.arxiv_2310_05243.isNilpotent_triangularSubalgebra_of_le_one`,
  `Papers.arxiv_2310_05243.not_isNilpotent_triangularSubalgebra`.
- **Upper-triangular linear reduction (Lemma 3)**:
  `Papers.arxiv_2310_05243.exists_upperLinear_mem_diff_triangularSubalgebra`.

## Source correspondence

- Section 1 (`arXiv:2310.05243v1`, Introduction, lines 88–89): local nilpotency and non-nilpotency
  of $u_n(K)$ (`Papers.arxiv_2310_05243.instIsLocallyNilpotentTriangularSubalgebra`,
  `Papers.arxiv_2310_05243.isLieAbelian_triangularSubalgebra_of_le_one`,
  `Papers.arxiv_2310_05243.isNilpotent_triangularSubalgebra_of_le_one`,
  `Papers.arxiv_2310_05243.not_isNilpotent_triangularSubalgebra`).
- `\label{lem2}` (Section 2, Lemma 3):
  `Papers.arxiv_2310_05243.exists_upperLinear_mem_diff_triangularSubalgebra`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_05243

open MvPolynomial
open scoped Nat

/-! ### 1. Local nilpotency, small-rank abelianness, and non-nilpotency of $u_n$ -/

section WeightedFiltration

private def triWeight (M : ℕ) {n : ℕ} (i : Fin n) : ℕ :=
  M ^ i.1

private def triWeightedDeg (M : ℕ) {n : ℕ} (m : Fin n →₀ ℕ) : ℕ :=
  ∑ j : Fin n, m j * triWeight M j

private theorem triWeightedDeg_zero (M : ℕ) {n : ℕ} :
    triWeightedDeg M (0 : Fin n →₀ ℕ) = 0 := by
  simp [triWeightedDeg]

private theorem triWeightedDeg_add (M : ℕ) {n : ℕ} (m₁ m₂ : Fin n →₀ ℕ) :
    triWeightedDeg M (m₁ + m₂) = triWeightedDeg M m₁ + triWeightedDeg M m₂ := by
  simp only [triWeightedDeg, Finsupp.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem triWeightedDeg_single_one (M : ℕ) {n : ℕ} (j : Fin n) :
    triWeightedDeg M (Finsupp.single j 1) = triWeight M j := by
  classical
  simp [triWeightedDeg, Finsupp.single_apply]

private theorem sum_fin_eq_finsupp_sum {n : ℕ} (m : Fin n →₀ ℕ) :
    ∑ j : Fin n, m j = m.sum fun _ e ↦ e := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]

private def triWeightFiltration {n : ℕ} {R : Type*} [CommRing R] (M k : ℕ) :
    Set (triangularSubalgebra n R) :=
  {D | ∀ i : Fin n, ∀ m ∈ (D.1 (X i)).support, triWeightedDeg M m + k ≤ triWeight M i}

private theorem zero_mem_triWeightFiltration {n : ℕ} {R : Type*} [CommRing R] (M k : ℕ) :
    (0 : triangularSubalgebra n R) ∈ triWeightFiltration (n := n) (R := R) M k := by
  intro i m hm
  change m ∈ ((0 : Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R)) (X i)).support
    at hm
  simp at hm

private theorem add_mem_triWeightFiltration {n : ℕ} {R : Type*} [CommRing R] {M k : ℕ}
    {D₁ D₂ : triangularSubalgebra n R}
    (h₁ : D₁ ∈ triWeightFiltration M k) (h₂ : D₂ ∈ triWeightFiltration M k) :
    D₁ + D₂ ∈ triWeightFiltration M k := by
  classical
  intro i m hm
  change m ∈ (D₁.1 (X i) + D₂.1 (X i)).support at hm
  rcases Finset.mem_union.mp (support_add hm) with hm₁ | hm₂
  · exact h₁ i m hm₁
  · exact h₂ i m hm₂

private theorem smul_mem_triWeightFiltration {n : ℕ} {R : Type*} [CommRing R] {M k : ℕ}
    (c : R) {D : triangularSubalgebra n R} (hD : D ∈ triWeightFiltration M k) :
    c • D ∈ triWeightFiltration M k := by
  intro i m hm
  change m ∈ (c • D.1 (X i)).support at hm
  exact hD i m (support_smul hm)

private theorem apply_poly_triWeightedDeg_le {n : ℕ} {R : Type*} [CommRing R] {M a b B : ℕ}
    {E : triangularSubalgebra n R} (hE : E ∈ triWeightFiltration M a)
    {p : MvPolynomial (Fin n) R} (hp : ∀ m₂ ∈ p.support, triWeightedDeg M m₂ + b ≤ B) :
    ∀ m ∈ (E.1 p).support, triWeightedDeg M m + (a + b) ≤ B := by
  classical
  intro m hm
  have hEp : E.1 p = ∑ j : Fin n, E.1 (X j) * pderiv j p := by
    have hsum := DFunLike.congr_fun (derivation_eq_sum_pderiv E.1) p
    have hcoe :=
      LinearMap.congr_fun
        (Derivation.coe_sum_linearMap Finset.univ fun j : Fin n ↦
          (E.1 (X j) • pderiv j : Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R)))
        p
    simp only [Derivation.coeFn_coe, LinearMap.sum_apply, smul_apply,
      smul_eq_mul] at hcoe
    exact hsum.trans hcoe
  rw [hEp, mem_support_iff, coeff_sum] at hm
  obtain ⟨j, _, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [coeff_mul] at hj_ne
  obtain ⟨uv, huv_anti, huv_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj_ne
  have hm_eq : uv.1 + uv.2 = m := Finset.mem_antidiagonal.mp huv_anti
  have hm₁ : uv.1 ∈ (E.1 (X j)).support := mem_support_iff.mpr (left_ne_zero_of_mul huv_ne)
  have hm' : (pderiv j p).coeff uv.2 ≠ 0 := right_ne_zero_of_mul huv_ne
  rw [coeff_pderiv] at hm'
  have hm₂ : uv.2 + Finsupp.single j 1 ∈ p.support :=
    mem_support_iff.mpr (left_ne_zero_of_mul hm')
  have h1 := hE j uv.1 hm₁
  have h2 := hp (uv.2 + Finsupp.single j 1) hm₂
  rw [triWeightedDeg_add, triWeightedDeg_single_one] at h2
  rw [← hm_eq, triWeightedDeg_add]
  omega

private theorem lie_mem_triWeightFiltration {n : ℕ} {R : Type*} [CommRing R] {M a b : ℕ}
    {D₁ D₂ : triangularSubalgebra n R}
    (h₁ : D₁ ∈ triWeightFiltration M a) (h₂ : D₂ ∈ triWeightFiltration M b) :
    ⁅D₁, D₂⁆ ∈ triWeightFiltration M (a + b) := by
  classical
  intro i m hm
  change m ∈ (D₁.1 (D₂.1 (X i)) - D₂.1 (D₁.1 (X i))).support at hm
  rw [sub_eq_add_neg, show -D₂.1 (D₁.1 (X i)) = (-1 : R) • D₂.1 (D₁.1 (X i)) by simp] at hm
  rcases Finset.mem_union.mp (support_add hm) with hm₁ | hm₂
  · exact apply_poly_triWeightedDeg_le h₁ (h₂ i) m hm₁
  · have hm₂' := support_smul hm₂
    have h21 := apply_poly_triWeightedDeg_le h₂ (h₁ i) m hm₂'
    omega

/-- Over every commutative ring `R` and `n : ℕ`, the triangular Lie subalgebra
`triangularSubalgebra n R` of polynomial derivations on `R[X_0, ..., X_{n-1}]` is
locally nilpotent. -/
instance instIsLocallyNilpotentTriangularSubalgebra (n : ℕ) (R : Type*) [CommRing R] :
    LieAlgebra.IsLocallyNilpotent (triangularSubalgebra n R) := by
  classical
  rw [LieAlgebra.isLocallyNilpotent_iff_finset R]
  intro F
  let dMax : ℕ := F.sup fun D ↦ Finset.univ.sup fun i : Fin n ↦ (D.1 (X i)).totalDegree
  let M : ℕ := max 2 (dMax + 2)
  have hM2 : 2 ≤ M := le_max_left 2 (dMax + 2)
  have hdMax : dMax + 2 ≤ M := le_max_right 2 (dMax + 2)
  have hF_mem : ∀ D ∈ F, D ∈ triWeightFiltration M 1 := by
    intro D hDF i m hm
    have hsupp : D.1 (X i) ∈ Algebra.adjoin R (X '' {j : Fin n | j < i}) := by
      rw [← supported_eq_adjoin_X]
      exact (mem_triangularSubalgebra_iff D.1).mp D.2 i
    have hvars := (mem_adjoin_image_X_iff {j : Fin n | j < i} (D.1 (X i))).mp hsupp m hm
    rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
    · have hm0 : m = 0 := by
        ext j
        by_contra hmj
        have hjlt : j < i := hvars j (Finsupp.mem_support_iff.mpr hmj)
        change j.1 < i.1 at hjlt
        omega
      subst hm0
      simp [triWeightedDeg_zero, triWeight, hi0]
    · let r : ℕ := i.1 - 1
      have hir : i.1 = r + 1 := by omega
      have hterm_le : ∀ j : Fin n, m j * triWeight M j ≤ m j * M ^ r := by
        intro j
        by_cases hmj : m j = 0
        · simp [hmj]
        · have hjlt : j < i := hvars j (Finsupp.mem_support_iff.mpr hmj)
          have hjr : j.1 ≤ r := by
            change j.1 < i.1 at hjlt
            omega
          exact Nat.mul_le_mul_left (m j) (Nat.pow_le_pow_right (by omega : 1 ≤ M) hjr)
      have hwdeg_le : triWeightedDeg M m ≤ (∑ j : Fin n, m j) * M ^ r := by
        calc
          triWeightedDeg M m ≤ ∑ j : Fin n, m j * M ^ r :=
            Finset.sum_le_sum fun j _ ↦ hterm_le j
          _ = (∑ j : Fin n, m j) * M ^ r := (Finset.sum_mul _ _ _).symm
      have hdeg_le_D : (∑ j : Fin n, m j) ≤ (D.1 (X i)).totalDegree := by
        rw [sum_fin_eq_finsupp_sum]
        exact le_totalDegree hm
      have hD_le_dMax : (D.1 (X i)).totalDegree ≤ dMax := by
        have h1 : (D.1 (X i)).totalDegree ≤
            Finset.univ.sup (fun k : Fin n ↦ (D.1 (X k)).totalDegree) :=
          Finset.le_sup (f := fun k : Fin n ↦ (D.1 (X k)).totalDegree) (Finset.mem_univ i)
        exact h1.trans
          (Finset.le_sup (f := fun E : triangularSubalgebra n R ↦
            Finset.univ.sup fun k : Fin n ↦ (E.1 (X k)).totalDegree) hDF)
      have hdeg_dMax : ∑ j : Fin n, m j ≤ dMax := hdeg_le_D.trans hD_le_dMax
      have hMr_pos : 1 ≤ M ^ r := Nat.one_le_pow r M (by omega)
      calc
        triWeightedDeg M m + 1 ≤ dMax * M ^ r + 1 := by
          have hmul := Nat.mul_le_mul_right (M ^ r) hdeg_dMax
          omega
        _ ≤ (dMax + 2) * M ^ r := by
          rw [add_mul, two_mul]
          omega
        _ ≤ M * M ^ r := Nat.mul_le_mul_right (M ^ r) hdMax
        _ = triWeight M i := by
          rw [triWeight, hir, pow_succ']
  let H := LieSubalgebra.lieSpan R (triangularSubalgebra n R) (F : Set (triangularSubalgebra n R))
  have hH_mem : ∀ x ∈ H, x ∈ triWeightFiltration M 1 := by
    intro x hx
    induction hx using LieSubalgebra.lieSpan_induction with
    | mem y hy => exact hF_mem y hy
    | zero => exact zero_mem_triWeightFiltration M 1
    | add _ _ _ _ hu hv => exact add_mem_triWeightFiltration hu hv
    | smul c _ _ hu => exact smul_mem_triWeightFiltration c hu
    | lie _ _ _ _ hu hv =>
      have h2 := lie_mem_triWeightFiltration hu hv
      intro i m hm
      have hle := h2 i m hm
      omega
  have hlcs_mem : ∀ (k : ℕ) (y : H),
      y ∈ LieModule.lowerCentralSeries R H H k → y.1 ∈ triWeightFiltration M (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro y _
      exact hH_mem y.1 y.2
    | succ k ih =>
      intro y hy
      rw [LieModule.lowerCentralSeries_succ, ← LieSubmodule.mem_toSubmodule,
        LieSubmodule.lieIdeal_oper_eq_linear_span'] at hy
      induction hy using Submodule.span_induction with
      | mem _ hz =>
        obtain ⟨a, _, b, hb, rfl⟩ := hz
        have hlie := lie_mem_triWeightFiltration (hH_mem a.1 a.2) (ih b hb)
        simpa [Nat.add_comm 1 (k + 1)] using hlie
      | zero => exact zero_mem_triWeightFiltration M (k + 1 + 1)
      | add _ _ _ _ h₁ h₂ => exact add_mem_triWeightFiltration h₁ h₂
      | smul c _ _ h => exact smul_mem_triWeightFiltration c h
  refine (LieModule.isNilpotent_iff R H H).mpr
    ⟨M ^ n, (LieSubmodule.eq_bot_iff _).mpr fun y hy ↦ ?_⟩
  have hy_filt := hlcs_mem (M ^ n) y hy
  apply Subtype.ext
  apply Subtype.ext
  refine derivation_ext fun i ↦ ?_
  change y.1.1 (X i) = 0
  by_contra hne
  obtain ⟨m, hm⟩ := support_nonempty.mpr hne
  have hbound := hy_filt i m hm
  have hpow : triWeight M i ≤ M ^ n :=
    Nat.pow_le_pow_right (by omega : 1 ≤ M) (le_of_lt i.2)
  omega

end WeightedFiltration

/-- For `n ≤ 1` and any commutative ring `R`, `triangularSubalgebra n R` is abelian. -/
theorem isLieAbelian_triangularSubalgebra_of_le_one {n : ℕ} (hn : n ≤ 1) (R : Type*)
    [CommRing R] : IsLieAbelian (triangularSubalgebra n R) := by
  refine ⟨fun x y ↦ Subtype.ext (derivation_ext fun i ↦ ?_)⟩
  have hset : ({j : Fin n | j < i} : Set (Fin n)) = ∅ := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Fin.lt_def]
    omega
  have hx_bot : x.1 (X i) ∈ (⊥ : Subalgebra R (MvPolynomial (Fin n) R)) := by
    have hx := (mem_triangularSubalgebra_iff x.1).mp x.2 i
    rwa [hset, supported_empty] at hx
  have hy_bot : y.1 (X i) ∈ (⊥ : Subalgebra R (MvPolynomial (Fin n) R)) := by
    have hy := (mem_triangularSubalgebra_iff y.1).mp y.2 i
    rwa [hset, supported_empty] at hy
  obtain ⟨cx, hcx⟩ := Algebra.mem_bot.mp hx_bot
  obtain ⟨cy, hcy⟩ := Algebra.mem_bot.mp hy_bot
  change ⁅x.1, y.1⁆ (X i) = 0
  rw [Derivation.commutator_apply, ← hcx, ← hcy, algebraMap_eq, derivation_C, derivation_C,
    sub_self]

/-- For `n ≤ 1` and any commutative ring `R`, `triangularSubalgebra n R` is nilpotent. -/
theorem isNilpotent_triangularSubalgebra_of_le_one {n : ℕ} (hn : n ≤ 1) (R : Type*)
    [CommRing R] : LieRing.IsNilpotent (triangularSubalgebra n R) := by
  have := isLieAbelian_triangularSubalgebra_of_le_one hn R
  infer_instance

private theorem pderiv_pow_X_pow_self {σ R : Type*} [CommRing R] (i : σ) (k : ℕ) :
    ((pderiv (R := R) i : Module.End R (MvPolynomial σ R)) ^ k) (X i ^ k) = C ((k ! : ℕ) : R) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : pderiv i ((X i : MvPolynomial σ R) ^ (k + 1)) =
        ((k + 1 : ℕ) : R) • X i ^ k := by
      rw [X_pow_eq_monomial, pderiv_monomial, X_pow_eq_monomial]
      have hexp : Finsupp.single i (k + 1) - Finsupp.single i 1 = Finsupp.single i k := by
        ext j
        by_cases hj : j = i
        · subst hj
          simp
        · simp [hj]
      rw [hexp, Finsupp.single_eq_same, one_mul, smul_monomial, smul_eq_mul, mul_one]
    rw [pow_succ, mul_apply_eq_comp, Derivation.coeFn_coe, hstep, map_smul, ih,
      Algebra.smul_def, algebraMap_eq, ← map_mul, Nat.factorial_succ]
    push_cast; rfl

private theorem coe_ad_pow_apply_subalgebra {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (H : LieSubalgebra R L) (u v : H) (k : ℕ) :
    (((LieAlgebra.ad R H u ^ k) v : H) : L) = (LieAlgebra.ad R L (u : L) ^ k) (v : L) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply,
      LieAlgebra.ad_apply, LieSubalgebra.coe_bracket, ih]

/-- For `2 ≤ n` and any characteristic-zero commutative ring `K`, the triangular Lie subalgebra
`triangularSubalgebra n K` is not nilpotent. -/
theorem not_isNilpotent_triangularSubalgebra {n : ℕ} (hn : 2 ≤ n) (K : Type*) [CommRing K]
    [CharZero K] : ¬ LieRing.IsNilpotent (triangularSubalgebra n K) := by
  intro hnil
  obtain ⟨k, hk⟩ := LieAlgebra.nilpotent_ad_of_nilpotent_algebra K (triangularSubalgebra n K)
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, hn⟩
  have hi₀₁ : i₀ < i₁ := by change (0 : ℕ) < 1; omega
  let x : triangularSubalgebra n K := ⟨pderiv i₀, pderiv_mem_triangularSubalgebra K i₀⟩
  let y : triangularSubalgebra n K :=
    ⟨(X i₀ ^ k : MvPolynomial (Fin n) K) • pderiv i₁,
      X_pow_smul_pderiv_mem_triangularSubalgebra K hi₀₁ k⟩
  have hzero : ((LieAlgebra.ad K (triangularSubalgebra n K) x ^ k) y : triangularSubalgebra n K) =
      0 := by rw [hk x, LinearMap.zero_apply]
  have hval := DFunLike.congr_fun (congrArg Subtype.val hzero) (X i₁)
  rw [coe_ad_pow_apply_subalgebra, ad_pderiv_pow_apply_X] at hval
  change ((pderiv (R := K) i₀ : Module.End K (MvPolynomial (Fin n) K)) ^ k)
    (((X i₀ ^ k : MvPolynomial (Fin n) K) • pderiv i₁) (X i₁)) = 0 at hval
  rw [smul_apply, pderiv_X_self, smul_eq_mul, mul_one, pderiv_pow_X_pow_self] at hval
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k) (C_eq_zero.mp hval)

/-! ### 2. Upper-triangular linear reduction (Lemma 3) -/

private theorem totalDegree_pderiv_lt_of_pos {n : ℕ} {R : Type*} [CommRing R] {M : ℕ}
    (hM : 1 ≤ M) (k : Fin n) {f : MvPolynomial (Fin n) R} (hf : f.totalDegree ≤ M) :
    (pderiv k f).totalDegree < M := by
  rw [totalDegree]
  refine Finset.sup_lt_iff (by omega : 0 < M) |>.mpr fun m' hm' ↦ ?_
  have hcoeff : (pderiv k f).coeff m' ≠ 0 := mem_support_iff.mp hm'
  rw [coeff_pderiv] at hcoeff
  have hm : m' + Finsupp.single k 1 ∈ f.support :=
    mem_support_iff.mpr (left_ne_zero_of_mul hcoeff)
  have hle : ((m' + Finsupp.single k 1).sum fun _ e ↦ e) ≤ M := (le_totalDegree hm).trans hf
  rw [← sum_fin_eq_finsupp_sum] at hle ⊢
  have hadd : ∑ j : Fin n, (m' + Finsupp.single k (1 : ℕ)) j = (∑ j : Fin n, m' j) + 1 := by
    classical
    simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  omega

/-- Over a characteristic-zero field `K`, every `K`-Lie subalgebra `S` of polynomial derivations on
`K[X_0, ..., X_{n-1}]` strictly containing `triangularSubalgebra n K` contains an
upper-triangular linear derivation `∑ i, ∑ j, Λ i j • (X j • pderiv i)` in
`S \ triangularSubalgebra n K` with `Λ i j = 0` for `j < i`. -/
theorem exists_upperLinear_mem_diff_triangularSubalgebra {n : ℕ} {K : Type*} [Field K]
    [CharZero K]
    {S : LieSubalgebra K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))}
    (hS : triangularSubalgebra n K < S) :
    ∃ Λ : Fin n → Fin n → K,
      (∀ i j : Fin n, j < i → Λ i j = 0) ∧
      (∑ i : Fin n, ∑ j : Fin n,
        Λ i j • ((X j : MvPolynomial (Fin n) K) • pderiv i :
          Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))) ∈ S ∧
      (∑ i : Fin n, ∑ j : Fin n,
        Λ i j • ((X j : MvPolynomial (Fin n) K) • pderiv i :
          Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))) ∉
          triangularSubalgebra n K := by
  classical
  let maxDeg : Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K) → ℕ :=
    fun E ↦ Finset.univ.sup fun i : Fin n ↦ (E (X i)).totalDegree
  obtain ⟨D₀, hD₀S, hD₀not⟩ := IsConcreteLE.exists_of_lt hS
  have hex : ∃ d : ℕ, ∃ E : Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K),
      E ∈ S ∧ E ∉ triangularSubalgebra n K ∧ maxDeg E = d :=
    ⟨maxDeg D₀, D₀, hD₀S, hD₀not, rfl⟩
  obtain ⟨D, hDS, hDnot, hDdeg⟩ := Nat.find_spec hex
  have hmin : ∀ E ∈ S, maxDeg E < maxDeg D → E ∈ triangularSubalgebra n K := by
    intro E hES hlt
    by_contra hEnot
    have hge := Nat.find_min' hex ⟨E, hES, hEnot, rfl⟩
    omega
  have hpos : 1 ≤ maxDeg D := by
    by_contra h0
    have hdeg0 : maxDeg D = 0 := by omega
    refine hDnot ((mem_triangularSubalgebra_iff D).mpr fun i ↦ ?_)
    have hi0 : (D (X i)).totalDegree = 0 := by
      have hle : (D (X i)).totalDegree ≤ maxDeg D :=
        Finset.le_sup (f := fun r : Fin n ↦ (D (X r)).totalDegree) (Finset.mem_univ i)
      omega
    rw [totalDegree_eq_zero_iff_eq_C.mp hi0, ← algebraMap_eq]
    exact Subalgebra.algebraMap_mem _ _
  have hpderiv_supp : ∀ i k : Fin n, pderiv k (D (X i)) ∈ supported K {r : Fin n | r < i} := by
    intro i k
    let E : Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K) :=
      ⁅(pderiv k : Derivation K _ _), D⁆
    have hES : E ∈ S := S.lie_mem (hS.le (pderiv_mem_triangularSubalgebra K k)) hDS
    have hEdeg : maxDeg E < maxDeg D := by
      refine (Finset.sup_lt_iff (by omega : 0 < maxDeg D)).mpr fun r _ ↦ ?_
      change (⁅(pderiv k : Derivation K _ _), D⁆ (X r)).totalDegree < maxDeg D
      rw [lie_pderiv_apply_X]
      exact totalDegree_pderiv_lt_of_pos hpos k
        (Finset.le_sup (f := fun s : Fin n ↦ (D (X s)).totalDegree) (Finset.mem_univ r))
    have hEtri := (mem_triangularSubalgebra_iff E).mp (hmin E hES hEdeg) i
    simpa [E, lie_pderiv_apply_X] using hEtri
  have hmonom : ∀ (i j : Fin n) (m : Fin n →₀ ℕ),
      m ∈ (D (X i)).support → i ≤ j → m j ≠ 0 → m = Finsupp.single j 1 := by
    intro i j m hm hij hmj
    have hsub_zero : ∀ k : Fin n, m k ≠ 0 → (m - Finsupp.single k (1 : ℕ)) j = 0 := by
      intro k hmk
      let m' : Fin n →₀ ℕ := m - Finsupp.single k 1
      have hm'_add : m' + Finsupp.single k 1 = m := by
        ext r
        by_cases hr : r = k
        · subst hr
          simp only [m', Finsupp.coe_add, Finsupp.tsub_apply, Pi.add_apply,
            Finsupp.single_eq_same]
          omega
        · simp [m', hr]
      have hm'_cast : (m' k : K) + 1 = (m k : K) := by
        have hnat : m' k + 1 = m k := by
          simp only [m', Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
        exact_mod_cast hnat
      have hm'_supp : m' ∈ (pderiv k (D (X i))).support := by
        rw [mem_support_iff, coeff_pderiv, hm'_add, hm'_cast]
        exact mul_ne_zero (mem_support_iff.mp hm) (Nat.cast_ne_zero.mpr hmk)
      have hsupp_adjoin : pderiv k (D (X i)) ∈ Algebra.adjoin K (X '' {r : Fin n | r < i}) := by
        rw [← supported_eq_adjoin_X]
        exact hpderiv_supp i k
      by_contra hmj_ne
      have hjlt : j < i :=
        (mem_adjoin_image_X_iff {r : Fin n | r < i} _).mp hsupp_adjoin m' hm'_supp j
          (Finsupp.mem_support_iff.mpr hmj_ne)
      exact not_lt_of_ge hij hjlt
    have hmj_eq : m j = 1 := by
      have h0 := hsub_zero j hmj
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same] at h0
      omega
    ext k
    by_cases hkj : k = j
    · subst hkj; simp [hmj_eq]
    · rw [Finsupp.single_apply, ite_eq_right (Ne.symm hkj)]
      by_contra hmk
      have h0 := hsub_zero k hmk
      rw [Finsupp.tsub_apply, Finsupp.single_apply, ite_eq_right hkj, Nat.sub_zero] at h0
      omega
  let Λ : Fin n → Fin n → K := fun i j ↦
    if i ≤ j then (D (X i)).coeff (Finsupp.single j 1) else 0
  have hΛ : ∀ i j : Fin n, j < i → Λ i j = 0 := fun i j hji ↦
    ite_eq_right (not_le_of_gt hji)
  let L_lin : Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K) :=
    ∑ i : Fin n, ∑ j : Fin n, Λ i j • ((X j : MvPolynomial (Fin n) K) • pderiv i)
  have hL_apply : ∀ i : Fin n,
      L_lin (X i) = ∑ j : Fin n, monomial (Finsupp.single j 1) (Λ i j) := by
    intro i
    have hcoe :=
      LinearMap.congr_fun
        (Derivation.coe_sum_linearMap Finset.univ fun a : Fin n ↦
          ∑ b : Fin n, Λ a b • ((X b : MvPolynomial (Fin n) K) • pderiv a :
            Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)))
        (X i)
    simp only [Derivation.coeFn_coe, LinearMap.sum_apply] at hcoe
    change L_lin (X i) = _
    rw [hcoe, Finset.sum_eq_single i]
    · have hcoe2 :=
        LinearMap.congr_fun
          (Derivation.coe_sum_linearMap Finset.univ fun b : Fin n ↦
            Λ i b • ((X b : MvPolynomial (Fin n) K) • pderiv i :
              Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)))
          (X i)
      simp only [Derivation.coeFn_coe, LinearMap.sum_apply, smul_apply, pderiv_X_self,
        smul_eq_mul, mul_one, Algebra.smul_def, algebraMap_eq] at hcoe2
      rw [hcoe2]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [X, C_mul_monomial, mul_one]
    · intro a _ hai
      have hcoe2 :=
        LinearMap.congr_fun
          (Derivation.coe_sum_linearMap Finset.univ fun b : Fin n ↦
            Λ a b • ((X b : MvPolynomial (Fin n) K) • pderiv a :
              Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)))
          (X i)
      simp only [Derivation.coeFn_coe, LinearMap.sum_apply, smul_apply,
        pderiv_X_of_ne (Ne.symm hai), smul_zero] at hcoe2
      simpa using hcoe2
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hL_coeff : ∀ (i : Fin n) (m : Fin n →₀ ℕ),
      (L_lin (X i)).coeff m = ∑ j : Fin n, if Finsupp.single j 1 = m then Λ i j else 0 := by
    intro i m
    rw [hL_apply i, coeff_sum]
    exact Finset.sum_congr rfl fun j _ ↦ coeff_monomial m (Finsupp.single j 1) (Λ i j)
  have hrem_tri : D - L_lin ∈ triangularSubalgebra n K := by
    rw [mem_triangularSubalgebra_iff]
    intro i
    rw [supported_eq_adjoin_X, mem_adjoin_image_X_iff]
    intro m hm j hj
    change j < i
    by_contra hnot_lt
    have hij : i ≤ j := le_of_not_gt hnot_lt
    have hmj : m j ≠ 0 := Finsupp.mem_support_iff.mp hj
    have hdiff_ne : (D (X i)).coeff m - (L_lin (X i)).coeff m ≠ 0 := by
      have hsub_c : (D (X i) - L_lin (X i)).coeff m =
          (D (X i)).coeff m - (L_lin (X i)).coeff m := by simp
      rw [mem_support_iff, sub_apply, hsub_c] at hm
      exact hm
    by_cases hms : m = Finsupp.single j 1
    · subst hms
      have hLc :
          (L_lin (X i)).coeff (Finsupp.single j 1) = (D (X i)).coeff (Finsupp.single j 1) := by
        rw [hL_coeff, Finset.sum_eq_single j]
        · simp [Λ, hij]
        · intro b _ hbj
          have hne : Finsupp.single b (1 : ℕ) ≠ Finsupp.single j 1 := fun heq ↦
            hbj ((Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)).mp heq)
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ j) hmem
      exact hdiff_ne (by rw [hLc, sub_self])
    · have hDc : (D (X i)).coeff m = 0 := by
        by_contra hD_ne; exact hms (hmonom i j m (mem_support_iff.mpr hD_ne) hij hmj)
      have hLc : (L_lin (X i)).coeff m = 0 := by
        rw [hL_coeff]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        split_ifs with hbs
        · subst hbs
          have hbj : b = j := by by_contra hne; simp [hne] at hmj
          exact absurd (hbj ▸ rfl) hms
        · rfl
      exact hdiff_ne (by rw [hDc, hLc, sub_zero])
  have hL_S : L_lin ∈ S :=
    (show L_lin = D - (D - L_lin) by abel) ▸ S.sub_mem hDS (hS.le hrem_tri)
  have hL_not : L_lin ∉ triangularSubalgebra n K := fun hL_tri ↦
    hDnot ((show D = (D - L_lin) + L_lin by abel) ▸
      (triangularSubalgebra n K).add_mem hrem_tri hL_tri)
  exact ⟨Λ, hΛ, hL_S, hL_not⟩

end Papers.arxiv_2310_05243
