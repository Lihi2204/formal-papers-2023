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

public import Papers.arxiv_2308_05834.MainTheorem
public import Papers.arxiv_2308_05834.ParkZhangHartogs

/-!
# Special Cases of the Bergman Kernel Formula (Section 5)

Explicit Bergman kernel theorems for all special families of monomial polyhedra in Section 5 of
Chakrabarti–Cinzori–Gaidhane–Gregory–Wright, derived directly by combining the general Bergman
kernel theorem (`bergmanKernel_monomialPolyhedron`) with the defining-matrix and polynomial
identities of `SpecialDomains` and `ParkZhangHartogs`.

## Main declarations

* `bijOn_monomialMap_monomialCoverDomain_of_det_eq_one`,
  `bergmanKernel_monomialPolyhedron_of_det_eq_one`, `bergmanKernel_hartogsTriangle`:
  unimodular monomial polyhedra ($\det B = 1$, Proposition 5.1, Eq. (5.2)), the
  bijection $\phi_{\mathrm{adj}\, B} : \Omega \to \mathcal{U}_B$, and the classical Hartogs triangle
  Bergman kernel.
* `bergmanKernel_monomialPolyhedron_fin_two`: Almughrabi's two-dimensional Bergman kernel formula
  (Proposition 5.3, Eqs. (5.4)–(5.5)).
* `bergmanKernel_signPatternMatrix₁`, `bergmanKernel_signPatternMatrix₂`,
  `isRelPrime_signPatternMatrices`: explicit canonical Bergman kernels for the two $3 \times 3$
  sign-pattern benchmark matrices in Section 5.3.
* `bergmanKernel_signatureOneDomain`: Bergman kernel of signature-$1$ domains $\mathcal{H}_k$
  (Proposition 5.11, Eqs. (5.12)–(5.13)).
* `bergmanKernel_genHartogsTriangle`: Park–Zhang Bergman kernel formula for generalized Hartogs
  triangles $\mathcal{G}_p$ (Proposition 5.24, Eq. (5.25)).

## Source correspondence (`main.tex`)

* Proposition 5.1, Eq. (5.2): `bijOn_monomialMap_monomialCoverDomain_of_det_eq_one`,
  `bergmanKernel_monomialPolyhedron_of_det_eq_one`, `bergmanKernel_hartogsTriangle`.
* Proposition 5.3, Eqs. (5.4), (5.5): `bergmanKernel_monomialPolyhedron_fin_two`.
* Section 5.3: `bergmanKernel_signPatternMatrix₁`, `bergmanKernel_signPatternMatrix₂`,
  `isRelPrime_signPatternMatrices`.
* Proposition 5.11, Eqs. (5.12), (5.13): `bergmanKernel_signatureOneDomain`.
* Proposition 5.24, Eq. (5.25), part (3): `bergmanKernel_genHartogsTriangle`.
-/

public section

open Complex Filter Function MeasureTheory Metric Set
open scoped BigOperators ComplexConjugate Matrix Topology

namespace Papers.arxiv_2308_05834

/-! ### 1. Domains birational to the unit polydisc ($\det B = 1$) -/

section Unimodular

private lemma exists_unique_adjugate_pos_of_no_neg_unimod {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hdet : 0 < B.det) (hadj : ∀ j k : Fin n, 0 ≤ Matrix.adjugate B j k) {m : Fin n}
    (hm : ∀ i k : Fin n, B i k < 0 → Matrix.adjugate B k m = 0) :
    ∃ κ : Fin n, 0 < Matrix.adjugate B κ m ∧
      (∀ k : Fin n, k ≠ κ → Matrix.adjugate B k m = 0) ∧
      (∀ r : Fin n, r ≠ m → B r κ = 0) ∧ B m κ * Matrix.adjugate B κ m = B.det := by
  let A := Matrix.adjugate B
  have hBA : ∀ r c : Fin n, ∑ k : Fin n, B r k * A k c = if r = c then B.det else 0 := fun r c ↦ by
    simpa [A, Matrix.mul_apply, Matrix.one_apply] using
      congr_fun (congr_fun (Matrix.mul_adjugate B) r) c
  have hAB : ∀ r c : Fin n, ∑ k : Fin n, A r k * B k c = if r = c then B.det else 0 := fun r c ↦ by
    simpa [A, Matrix.mul_apply, Matrix.one_apply] using
      congr_fun (congr_fun (Matrix.adjugate_mul B) r) c
  have hcol_supp : ∀ k : Fin n, 0 < A k m → (∀ r : Fin n, r ≠ m → B r k = 0) ∧ 0 < B m k := by
    intro k hk_pos
    have hB_nn : ∀ r : Fin n, 0 ≤ B r k := fun r ↦ by
      by_contra hneg; push Not at hneg; exact hk_pos.ne' (hm r k hneg)
    have hr0 : ∀ r : Fin n, r ≠ m → B r k = 0 := fun r hrm ↦ by
      have hterm_nn : ∀ c ∈ (Finset.univ : Finset (Fin n)), 0 ≤ B r c * A c m := fun c _ ↦ by
        rcases eq_or_lt_of_le (hadj c m) with hc0 | hc_pos
        · rw [show A c m = 0 from hc0.symm, mul_zero]
        · exact mul_nonneg (by by_contra hn; push Not at hn; exact hc_pos.ne' (hm r c hn)) hc_pos.le
      rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp
        (by simp [hBA r m, hrm]) k (Finset.mem_univ k)) with hBk0 | hAkm0
      · exact hBk0
      · exact (hk_pos.ne' hAkm0).elim
    refine ⟨hr0, ?_⟩
    rcases eq_or_lt_of_le (hB_nn m) with h0 | hpos
    · exact absurd (Matrix.det_eq_zero_of_column_eq_zero k fun r ↦
        if hrm : r = m then hrm ▸ h0.symm else hr0 r hrm) hdet.ne'
    · exact hpos
  obtain ⟨κ, hκ_pos⟩ : ∃ κ : Fin n, 0 < A κ m := by
    by_contra hall; push Not at hall
    have hall0 : ∀ k : Fin n, A k m = 0 := fun k ↦ le_antisymm (hall k) (hadj k m)
    have hmm := hBA m m; simp only [hall0, mul_zero, Finset.sum_const_zero, ↓reduceIte] at hmm
    exact hdet.ne hmm
  have huniq : ∀ k : Fin n, k ≠ κ → A k m = 0 := fun k hkκ ↦ by
    rcases eq_or_lt_of_le (hadj k m) with hk0 | hk_pos
    · exact hk0.symm
    · obtain ⟨hk_supp, hBmk_pos⟩ := hcol_supp k hk_pos
      have hAB0 : ∑ r : Fin n, A κ r * B r k = 0 := by simp [hAB κ k, hkκ.symm]
      rw [Finset.sum_eq_single m (fun r _ hrm ↦ by rw [hk_supp r hrm, mul_zero])
        (fun hm' ↦ (hm' (Finset.mem_univ m)).elim)] at hAB0
      exact ((mul_pos hκ_pos hBmk_pos).ne' hAB0).elim
  refine ⟨κ, hκ_pos, huniq, (hcol_supp κ hκ_pos).1, ?_⟩
  have hmm := hBA m m; simp only [↓reduceIte] at hmm
  rw [← hmm, Finset.sum_eq_single κ (fun k _ hkκ ↦ by rw [huniq k hkκ, mul_zero])
    (fun hκ ↦ (hκ (Finset.mem_univ κ)).elim)]

private lemma row_structure_of_zero_coord_of_det_eq_one {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hpos : 0 < B.det) (hdet : B.det = 1) (hadj : ∀ j k : Fin n, 0 ≤ Matrix.adjugate B j k)
    (x : EuclideanSpace ℂ (Fin n)) (hx : x ∈ monomialCoverDomain B) (m : Fin n) (hxm : x m = 0) :
    ∃ κ : Fin n, monomialAdjugateNat B κ m = 1 ∧
      (∀ k : Fin n, k ≠ κ → monomialAdjugateNat B k m = 0) ∧
      (∀ r : Fin n, r ≠ m → B r κ = 0) ∧ B m κ = 1 := by
  have hxm_fac := (mem_monomialCoverDomain_iff.mp hx) m
  rw [monomialCoverFactor_def] at hxm_fac
  by_cases hcond : ∀ i k : Fin n, B i k < 0 → Matrix.adjugate B k m = 0
  · obtain ⟨κ, hκ_pos, huniq, hsupp, hprod⟩ :=
      exists_unique_adjugate_pos_of_no_neg_unimod hpos hadj hcond
    have h1 : B m κ * Matrix.adjugate B κ m = 1 := hprod.trans hdet
    have hA_le : Matrix.adjugate B κ m ≤ 1 := Int.le_of_dvd zero_lt_one ⟨B m κ, by linarith⟩
    have hA_eq : Matrix.adjugate B κ m = 1 := by omega
    have hB_eq : B m κ = 1 := by nlinarith
    refine ⟨κ, by rw [monomialAdjugateNat_apply, hA_eq]; rfl, fun k hk ↦ ?_, hsupp, hB_eq⟩
    rw [monomialAdjugateNat_apply, huniq k hk]; rfl
  · simp only [hcond, ↓reduceIte, Set.mem_sdiff, mem_singleton_iff] at hxm_fac
    exact (hxm_fac.2 hxm).elim

/-- When $\det B = 1$, the proper holomorphic map $\phi_{\mathrm{adj}\, B} : \Omega \to
\mathcal{U}_B$ (Proposition 3.8) is a bijection from `monomialCoverDomain B`
onto `monomialPolyhedron B`. -/
theorem bijOn_monomialMap_monomialCoverDomain_of_det_eq_one {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : IsMonomialPolyhedronMatrix B) (hdet : B.det = 1) :
    BijOn (monomialMap (monomialAdjugateNat B)) (monomialCoverDomain B) (monomialPolyhedron B) := by
  have hpos : 0 < B.det := by omega
  have hadj : ∀ j k : Fin n, 0 ≤ Matrix.adjugate B j k :=
    adjugate_nonneg_of_isMonomialPolyhedronMatrix hB hpos
  have hBA : ∀ r c : Fin n,
      ∑ k : Fin n, B r k * (monomialAdjugateNat B k c : ℤ) = if r = c then 1 else 0 :=
    fun r c ↦ by
      have hcast : ∀ k : Fin n, (monomialAdjugateNat B k c : ℤ) = Matrix.adjugate B k c :=
        fun k ↦ by rw [monomialAdjugateNat_apply, Int.natAbs_of_nonneg (hadj k c)]
      simp_rw [hcast]
      have hmul := congr_fun (congr_fun (Matrix.mul_adjugate B) r) c
      simpa [Matrix.mul_apply, Matrix.one_apply, hdet] using hmul
  refine ⟨mapsTo_monomialMap_monomialCoverDomain hB hpos, ?_,
    surjOn_monomialMap_monomialCoverDomain hB hpos⟩
  intro x hx y hy hxy
  have hzero_imp : ∀ (u v : EuclideanSpace ℂ (Fin n)), u ∈ monomialCoverDomain B →
      v ∈ monomialCoverDomain B →
      monomialMap (monomialAdjugateNat B) u = monomialMap (monomialAdjugateNat B) v →
      ∀ m : Fin n, u m = 0 → v m = 0 := by
    intro u v hu hv huv m hum
    obtain ⟨κ, hAκm, huniq₀, _, hBmκ₀⟩ :=
      row_structure_of_zero_coord_of_det_eq_one hpos hdet hadj u hu m hum
    have hκ_eq := congrArg (fun w : EuclideanSpace ℂ (Fin n) ↦ w κ) huv
    simp only [monomialMap_apply] at hκ_eq
    have hu_prod : (∏ c : Fin n, u c ^ monomialAdjugateNat B κ c) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ m) (by rw [hum, hAκm, pow_one])
    rw [hu_prod] at hκ_eq
    rcases Finset.prod_eq_zero_iff.mp hκ_eq.symm with ⟨c, _, hc0⟩
    by_cases hcm : c = m
    · subst hcm
      by_contra hvm
      exact pow_ne_zero _ hvm hc0
    · have hAc_ne : monomialAdjugateNat B κ c ≠ 0 := fun h0 ↦ by
        rw [h0, pow_zero] at hc0; exact one_ne_zero hc0
      have hvc0 : v c = 0 := by
        by_contra hvc
        exact pow_ne_zero _ hvc hc0
      obtain ⟨κ', _, huniq', hsupp', _⟩ :=
        row_structure_of_zero_coord_of_det_eq_one hpos hdet hadj v hv c hvc0
      by_cases hκ'κ : κ' = κ
      · subst hκ'κ
        have h0 := hsupp' m (Ne.symm hcm)
        omega
      · exact (hAc_ne (huniq' κ (Ne.symm hκ'κ))).elim
  have hzero_iff : ∀ m : Fin n, x m = 0 ↔ y m = 0 := fun m ↦
    ⟨hzero_imp x y hx hy hxy m, hzero_imp y x hy hx hxy.symm m⟩
  have hnonzero_eq : ∀ m : Fin n, x m ≠ 0 → x m = y m := by
    intro m hxm_ne
    have hym_ne : y m ≠ 0 := fun h ↦ hxm_ne ((hzero_iff m).mpr h)
    have hsupp_row : ∀ k : Fin n, B m k ≠ 0 →
        ∀ c : Fin n, monomialAdjugateNat B k c ≠ 0 → x c ≠ 0 := by
      intro k hBmk c hAkc hxc0
      obtain ⟨κ, _, huniq, hsupp, _⟩ :=
        row_structure_of_zero_coord_of_det_eq_one hpos hdet hadj x hx c hxc0
      have hkκ : k = κ := by
        by_contra hne; exact hAkc (huniq k hne)
      subst hkκ
      by_cases hmc : m = c
      · subst hmc; exact hxm_ne hxc0
      · exact hBmk (hsupp m hmc)
    let w : Fin n → ℂ := fun c ↦ if x c = 0 then 1 else x c / y c
    have hw_ne : ∀ c : Fin n, w c ≠ 0 := fun c ↦ by
      dsimp only [w]
      split_ifs with hxc0
      · exact one_ne_zero
      · exact div_ne_zero hxc0 fun hyc0 ↦ hxc0 ((hzero_iff c).mpr hyc0)
    have hrow_one : ∀ k : Fin n, B m k ≠ 0 →
        (∏ c : Fin n, w c ^ monomialAdjugateNat B k c) = 1 := by
      intro k hBmk
      have hkx := congrArg (fun v : EuclideanSpace ℂ (Fin n) ↦ v k) hxy
      simp only [monomialMap_apply] at hkx
      have hy_prod_ne : (∏ c : Fin n, y c ^ monomialAdjugateNat B k c) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun c _ ↦ by
          by_cases hAkc : monomialAdjugateNat B k c = 0
          · rw [hAkc, pow_zero]; exact one_ne_zero
          · have hxc_ne := hsupp_row k hBmk c hAkc
            exact pow_ne_zero _ fun hyc0 ↦ hxc_ne ((hzero_iff c).mpr hyc0)
      have hquot :
          (∏ c : Fin n, x c ^ monomialAdjugateNat B k c) /
            (∏ c : Fin n, y c ^ monomialAdjugateNat B k c) = 1 :=
        (div_eq_one_iff_eq hy_prod_ne).mpr hkx
      rw [← Finset.prod_div_distrib] at hquot
      rw [← hquot]
      refine Finset.prod_congr rfl fun c _ ↦ ?_
      by_cases hAkc : monomialAdjugateNat B k c = 0
      · rw [hAkc, pow_zero, pow_zero, pow_zero, div_one]
      · have hxc_ne := hsupp_row k hBmk c hAkc
        simp [w, hxc_ne, div_pow]
    have hwm_one : w m = 1 := by
      have hexp : (∏ k : Fin n, (∏ c : Fin n, w c ^ monomialAdjugateNat B k c) ^ B m k) = 1 :=
        Finset.prod_eq_one fun k _ ↦ by
          by_cases hBmk : B m k = 0
          · simp [hBmk]
          · rw [hrow_one k hBmk, one_zpow]
      have hlhs : (∏ k : Fin n, (∏ c : Fin n, w c ^ monomialAdjugateNat B k c) ^ B m k) = w m := by
        have hstep : ∀ k : Fin n, (∏ c : Fin n, w c ^ monomialAdjugateNat B k c) ^ B m k =
            ∏ c : Fin n, w c ^ (B m k * (monomialAdjugateNat B k c : ℤ)) := fun k ↦ by
          classical
          have hall : ∀ s : Finset (Fin n),
              (∏ c ∈ s, w c ^ monomialAdjugateNat B k c) ^ B m k =
                ∏ c ∈ s, w c ^ (B m k * (monomialAdjugateNat B k c : ℤ)) := fun s ↦ by
            induction s using Finset.induction with
            | empty => simp
            | insert a s ha ih =>
                rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_zpow, ih,
                  ← zpow_natCast (w a) (monomialAdjugateNat B k a), ← zpow_mul,
                  mul_comm (B m k)]
          exact hall Finset.univ
        simp_rw [hstep]
        rw [Finset.prod_comm]
        have hcol : ∀ c : Fin n,
            (∏ k : Fin n, w c ^ (B m k * (monomialAdjugateNat B k c : ℤ))) =
              w c ^ (∑ k : Fin n, B m k * (monomialAdjugateNat B k c : ℤ)) := fun c ↦ by
          classical
          have hall : ∀ s : Finset (Fin n),
              (∏ k ∈ s, w c ^ (B m k * (monomialAdjugateNat B k c : ℤ))) =
                w c ^ (∑ k ∈ s, B m k * (monomialAdjugateNat B k c : ℤ)) := fun s ↦ by
            induction s using Finset.induction with
            | empty => simp
            | insert a s ha ih =>
                rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ (hw_ne c), ih]
          exact hall Finset.univ
        simp_rw [hcol, hBA m]
        rw [Finset.prod_eq_single m]
        · simp
        · intro c _ hcm; simp [Ne.symm hcm]
        · intro hm; exact (hm (Finset.mem_univ m)).elim
      exact hlhs.symm.trans hexp
    dsimp only [w] at hwm_one
    simp only [hxm_ne, ↓reduceIte] at hwm_one
    exact (div_eq_one_iff_eq hym_ne).mp hwm_one
  ext m
  by_cases hxm : x m = 0
  · rw [hxm, (hzero_iff m).mp hxm]
  · exact hnonzero_eq m hxm

/-- **Unimodular Bergman kernel formula** (Proposition 5.1, Eq. (5.2)): when
$\det B = 1$, the Bergman kernel of the monomial polyhedron $\mathcal{U}_B \subset \mathbb{C}^n$
simplifies to the single-monomial numerator formula
$$K_{\mathcal{U}_B}(p, q) = \frac{1}{\pi^n}
\frac{t^{\mathbbm{1}|B| - \mathbbm{1}}}{\prod_{j=1}^n (t^{(b_-)^j} - t^{(b_+)^j})^2},
\qquad t = p \odot \overline{q}.$$ -/
theorem bergmanKernel_monomialPolyhedron_of_det_eq_one {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : IsMonomialPolyhedronMatrix B) (hdet : B.det = 1)
    {p q : EuclideanSpace ℂ (Fin n)} (hp : p ∈ monomialPolyhedron B)
    (hq : q ∈ monomialPolyhedron B) :
    bergmanKernel volume (monomialPolyhedron B) p q =
      (1 / (Real.pi : ℂ) ^ n) *
        (vecPow (sesquiProd p q) (fun j ↦ (∑ k : Fin n, matrixAbs B k j) - 1) /
          ∏ j : Fin n,
            (vecPow (sesquiProd p q) (matrixNegPart B j) -
              vecPow (sesquiProd p q) (matrixPosPart B j)) ^ 2) := by
  have hpos : 0 < B.det := by omega
  rw [bergmanKernel_monomialPolyhedron hB hpos hp hq, hdet, Int.cast_one, one_pow, mul_one,
    aeval_monomialNumeratorPoly_of_det_eq_one hdet, aeval_monomialDenominatorPoly]

/-- Explicit Bergman kernel of the classical Hartogs triangle
$\mathcal{H} = \{(z_0, z_1) \in \mathbb{C}^2 : \|z_0\| < \|z_1\| < 1\}$:
$$K_{\mathcal{H}}(p, q) = \frac{1}{\pi^2} \frac{p_1 \overline{q_1}}
{(p_1 \overline{q_1} - p_0 \overline{q_0})^2 (1 - p_1 \overline{q_1})^2}.$$ -/
theorem bergmanKernel_hartogsTriangle {p q : EuclideanSpace ℂ (Fin 2)}
    (hp : p ∈ {z : EuclideanSpace ℂ (Fin 2) | ‖z 0‖ < ‖z 1‖ ∧ ‖z 1‖ < 1})
    (hq : q ∈ {z : EuclideanSpace ℂ (Fin 2) | ‖z 0‖ < ‖z 1‖ ∧ ‖z 1‖ < 1}) :
    bergmanKernel volume {z : EuclideanSpace ℂ (Fin 2) | ‖z 0‖ < ‖z 1‖ ∧ ‖z 1‖ < 1} p q =
      (1 / (Real.pi : ℂ) ^ 2) *
        ((p 1 * conj (q 1)) /
          ((p 1 * conj (q 1) - p 0 * conj (q 0)) ^ 2 * (1 - p 1 * conj (q 1)) ^ 2)) := by
  have hdet : hartogsMatrix.det = 1 := by rw [Matrix.det_fin_two, hartogsMatrix_def]; decide
  rw [← monomialPolyhedron_hartogsMatrix] at hp hq ⊢
  rw [bergmanKernel_monomialPolyhedron_of_det_eq_one isMonomialPolyhedronMatrix_hartogsMatrix
    hdet hp hq]
  have habs0 : (∑ k : Fin 2, matrixAbs hartogsMatrix k 0) - 1 = 0 := by
    rw [Fin.sum_univ_two, matrixAbs_apply, matrixAbs_apply, hartogsMatrix_def]; decide
  have habs1 : (∑ k : Fin 2, matrixAbs hartogsMatrix k 1) - 1 = 1 := by
    rw [Fin.sum_univ_two, matrixAbs_apply, matrixAbs_apply, hartogsMatrix_def]; decide
  have hnum : vecPow (sesquiProd p q) (fun j ↦ (∑ k : Fin 2, matrixAbs hartogsMatrix k j) - 1) =
      p 1 * conj (q 1) := by
    rw [vecPow_def, Fin.prod_univ_two, habs0, habs1, pow_zero, one_mul, pow_one, sesquiProd_apply]
  have hden : (∏ j : Fin 2, (vecPow (sesquiProd p q) (matrixNegPart hartogsMatrix j) -
      vecPow (sesquiProd p q) (matrixPosPart hartogsMatrix j)) ^ 2) =
      (p 1 * conj (q 1) - p 0 * conj (q 0)) ^ 2 * (1 - p 1 * conj (q 1)) ^ 2 := by
    rw [Fin.prod_univ_two]
    simp only [vecPow_def, Fin.prod_univ_two]
    have hn00 : matrixNegPart hartogsMatrix 0 0 = 0 := by
      rw [matrixNegPart_apply, hartogsMatrix_def]; decide
    have hn01 : matrixNegPart hartogsMatrix 0 1 = 1 := by
      rw [matrixNegPart_apply, hartogsMatrix_def]; decide
    have hn10 : matrixNegPart hartogsMatrix 1 0 = 0 := by
      rw [matrixNegPart_apply, hartogsMatrix_def]; decide
    have hn11 : matrixNegPart hartogsMatrix 1 1 = 0 := by
      rw [matrixNegPart_apply, hartogsMatrix_def]; decide
    have hp00 : matrixPosPart hartogsMatrix 0 0 = 1 := by
      rw [matrixPosPart_apply, hartogsMatrix_def]; decide
    have hp01 : matrixPosPart hartogsMatrix 0 1 = 0 := by
      rw [matrixPosPart_apply, hartogsMatrix_def]; decide
    have hp10 : matrixPosPart hartogsMatrix 1 0 = 0 := by
      rw [matrixPosPart_apply, hartogsMatrix_def]; decide
    have hp11 : matrixPosPart hartogsMatrix 1 1 = 1 := by
      rw [matrixPosPart_apply, hartogsMatrix_def]; decide
    rw [hn00, hn01, hn10, hn11, hp00, hp01, hp10, hp11]
    simp [sesquiProd_apply]
  rw [hnum, hden]

end Unimodular

/-! ### 2. Almughrabi's two-dimensional formula ($n = 2$) -/

section Almughrabi

/-- **Almughrabi's two-dimensional Bergman kernel formula** (Proposition 5.3,
Eqs. (5.4), (5.5)) for any two-dimensional monomial polyhedron
$\mathcal{U}_B \subset \mathbb{C}^2$ with $\det B > 0$, expressed in terms of $A = \mathrm{adj}\, B$
and $t_j = p_j \overline{q_j}$:
$$K_{\mathcal{U}_B}(p, q) = \frac{1}{\pi^2 \det A} \cdot
\frac{\sum_{\nu \in \mathbb{N}^2} \mathrm{D}_{\det A}(\zeta_1(\nu))
\mathrm{D}_{\det A}(\zeta_2(\nu)) t_1^{\nu_1} t_2^{\nu_2}}
{(t_2^{a^1_2} - t_1^{a^2_2})^2 (t_1^{a^2_1} - t_2^{a^1_1})^2}.$$ -/
theorem bergmanKernel_monomialPolyhedron_fin_two {B : Matrix (Fin 2) (Fin 2) ℤ}
    (hB : IsMonomialPolyhedronMatrix B) (hdet : 0 < B.det)
    {p q : EuclideanSpace ℂ (Fin 2)} (hp : p ∈ monomialPolyhedron B)
    (hq : q ∈ monomialPolyhedron B) :
    bergmanKernel volume (monomialPolyhedron B) p q =
      (1 / ((Real.pi : ℂ) ^ 2 * ((Matrix.adjugate B).det : ℂ))) *
        ((∑' ν : Fin 2 → ℕ,
            ((triangleWeight (Matrix.adjugate B).det (almughrabiZeta (Matrix.adjugate B) 0 ν) *
                triangleWeight (Matrix.adjugate B).det (almughrabiZeta (Matrix.adjugate B) 1 ν) :
              ℤ) : ℂ) * ((sesquiProd p q) 0 ^ ν 0 * (sesquiProd p q) 1 ^ ν 1)) /
          ((sesquiProd p q 1 ^ (Matrix.adjugate B 0 1).natAbs -
              sesquiProd p q 0 ^ (Matrix.adjugate B 1 1).natAbs) ^ 2 *
            (sesquiProd p q 0 ^ (Matrix.adjugate B 1 0).natAbs -
              sesquiProd p q 1 ^ (Matrix.adjugate B 0 0).natAbs) ^ 2)) := by
  have hadj : ∀ i j : Fin 2, 0 ≤ Matrix.adjugate B i j :=
    adjugate_nonneg_of_isMonomialPolyhedronMatrix hB hdet
  have hdetA : (Matrix.adjugate B).det = B.det := by simpa using Matrix.det_adjugate B
  rw [bergmanKernel_monomialPolyhedron hB hdet hp hq, show (2 : ℕ) - 1 = 1 from rfl, pow_one,
    ← tsum_almughrabiNumerator hdet hadj (sesquiProd p q),
    aeval_monomialDenominatorPoly_fin_two hadj (sesquiProd p q), ← hdetA]

end Almughrabi

/-! ### 3. Three-dimensional sign-pattern benchmarks -/

section SignPatterns

/-- Explicit canonical Bergman kernel of the first $3 \times 3$ sign-pattern benchmark polyhedron
$\mathcal{U}_{B_1}$, where
$B_1 = \begin{pmatrix} 1 & 0 & -1 \\ 0 & 1 & 0 \\ 0 & 0 & 1 \end{pmatrix}$:
$$K_{\mathcal{U}_{B_1}}(p, q) = \frac{1}{\pi^3} \frac{t_2}{(t_2 - t_0)^2 (1 - t_1)^2 (1 - t_2)^2}.$$
-/
theorem bergmanKernel_signPatternMatrix₁ {p q : EuclideanSpace ℂ (Fin 3)}
    (hp : p ∈ monomialPolyhedron signPatternMatrix₁)
    (hq : q ∈ monomialPolyhedron signPatternMatrix₁) :
    bergmanKernel volume (monomialPolyhedron signPatternMatrix₁) p q =
      (1 / (Real.pi : ℂ) ^ 3) *
        (sesquiProd p q 2 /
          ((sesquiProd p q 2 - sesquiProd p q 0) ^ 2 *
            (1 - sesquiProd p q 1) ^ 2 * (1 - sesquiProd p q 2) ^ 2)) := by
  rw [bergmanKernel_monomialPolyhedron_of_det_eq_one isMonomialPolyhedronMatrix_signPatternMatrix₁
    det_signPatternMatrix₁ hp hq]
  have habs0 : (∑ k : Fin 3, matrixAbs signPatternMatrix₁ k 0) - 1 = 0 := by
    rw [Fin.sum_univ_three]; simp [matrixAbs_apply]
  have habs1 : (∑ k : Fin 3, matrixAbs signPatternMatrix₁ k 1) - 1 = 0 := by
    rw [Fin.sum_univ_three]; simp [matrixAbs_apply]
  have habs2 : (∑ k : Fin 3, matrixAbs signPatternMatrix₁ k 2) - 1 = 1 := by
    rw [Fin.sum_univ_three]; simp [matrixAbs_apply]
  have hnum : vecPow (sesquiProd p q)
      (fun j ↦ (∑ k : Fin 3, matrixAbs signPatternMatrix₁ k j) - 1) = sesquiProd p q 2 := by
    rw [vecPow_def, Fin.prod_univ_three, habs0, habs1, habs2]; simp
  have hden : (∏ j : Fin 3, (vecPow (sesquiProd p q) (matrixNegPart signPatternMatrix₁ j) -
      vecPow (sesquiProd p q) (matrixPosPart signPatternMatrix₁ j)) ^ 2) =
      (sesquiProd p q 2 - sesquiProd p q 0) ^ 2 *
        (1 - sesquiProd p q 1) ^ 2 * (1 - sesquiProd p q 2) ^ 2 := by
    rw [Fin.prod_univ_three]
    simp only [vecPow_def, Fin.prod_univ_three, matrixNegPart_apply, matrixPosPart_apply,
      signPatternMatrix₁_apply]
    norm_num
  rw [hnum, hden]

/-- Explicit canonical Bergman kernel of the second $3 \times 3$ sign-pattern benchmark polyhedron
$\mathcal{U}_{B_2}$, where
$B_2 = \begin{pmatrix} 1 & -1 & 1 \\ 0 & 1 & -1 \\ 0 & 0 & 1 \end{pmatrix}$:
$$K_{\mathcal{U}_{B_2}}(p, q) = \frac{1}{\pi^3}
\frac{t_1 t_2^2}{(t_1 - t_0 t_2)^2 (t_2 - t_1)^2 (1 - t_2)^2}.$$ -/
theorem bergmanKernel_signPatternMatrix₂ {p q : EuclideanSpace ℂ (Fin 3)}
    (hp : p ∈ monomialPolyhedron signPatternMatrix₂)
    (hq : q ∈ monomialPolyhedron signPatternMatrix₂) :
    bergmanKernel volume (monomialPolyhedron signPatternMatrix₂) p q =
      (1 / (Real.pi : ℂ) ^ 3) *
        ((sesquiProd p q 1 * sesquiProd p q 2 ^ 2) /
          ((sesquiProd p q 1 - sesquiProd p q 0 * sesquiProd p q 2) ^ 2 *
            (sesquiProd p q 2 - sesquiProd p q 1) ^ 2 * (1 - sesquiProd p q 2) ^ 2)) := by
  rw [bergmanKernel_monomialPolyhedron_of_det_eq_one isMonomialPolyhedronMatrix_signPatternMatrix₂
    det_signPatternMatrix₂ hp hq]
  have habs0 : (∑ k : Fin 3, matrixAbs signPatternMatrix₂ k 0) - 1 = 0 := by
    rw [Fin.sum_univ_three]; simp [matrixAbs_apply]
  have habs1 : (∑ k : Fin 3, matrixAbs signPatternMatrix₂ k 1) - 1 = 1 := by
    rw [Fin.sum_univ_three]; simp [matrixAbs_apply]
  have habs2 : (∑ k : Fin 3, matrixAbs signPatternMatrix₂ k 2) - 1 = 2 := by
    rw [Fin.sum_univ_three]; simp [matrixAbs_apply]
  have hnum : vecPow (sesquiProd p q)
      (fun j ↦ (∑ k : Fin 3, matrixAbs signPatternMatrix₂ k j) - 1) =
      sesquiProd p q 1 * sesquiProd p q 2 ^ 2 := by
    rw [vecPow_def, Fin.prod_univ_three, habs0, habs1, habs2]; simp
  have hden : (∏ j : Fin 3, (vecPow (sesquiProd p q) (matrixNegPart signPatternMatrix₂ j) -
      vecPow (sesquiProd p q) (matrixPosPart signPatternMatrix₂ j)) ^ 2) =
      (sesquiProd p q 1 - sesquiProd p q 0 * sesquiProd p q 2) ^ 2 *
        (sesquiProd p q 2 - sesquiProd p q 1) ^ 2 * (1 - sesquiProd p q 2) ^ 2 := by
    rw [Fin.prod_univ_three]
    simp only [vecPow_def, Fin.prod_univ_three, matrixNegPart_apply, matrixPosPart_apply,
      signPatternMatrix₂_apply]
    norm_num
  rw [hnum, hden]

/-- Both $3 \times 3$ sign-pattern benchmark matrices have canonical (coprime) numerator and
denominator polynomials. -/
theorem isRelPrime_signPatternMatrices :
    IsRelPrime (monomialNumeratorPoly signPatternMatrix₁)
      (monomialDenominatorPoly signPatternMatrix₁) ∧
    IsRelPrime (monomialNumeratorPoly signPatternMatrix₂)
      (monomialDenominatorPoly signPatternMatrix₂) := by
  refine ⟨isRelPrime_monomialNumeratorPoly_monomialDenominatorPoly
      isMonomialPolyhedronMatrix_signPatternMatrix₁ (by rw [det_signPatternMatrix₁]; omega)
      fun j ↦ ?_,
    isRelPrime_monomialNumeratorPoly_monomialDenominatorPoly
      isMonomialPolyhedronMatrix_signPatternMatrix₂ (by rw [det_signPatternMatrix₂]; omega)
      fun j ↦ ?_⟩
  · rw [rowGcd_def, signPatternMatrix₁_def]; fin_cases j <;> decide
  · rw [rowGcd_def, signPatternMatrix₂_def]; fin_cases j <;> decide

end SignPatterns

/-! ### 4. Signature-$1$ domains $\mathcal{H}_k$ -/

section SignatureOne

/-- **Signature-$1$ Bergman kernel formula** (Proposition 5.11, Eqs. (5.12),
(5.13)): Bergman kernel of the signature-$1$ domain
$\mathcal{H}_k = \{z \in \mathbb{D}^n : \|z_0\|^{k_0} < \prod_{j \neq 0} \|z_j\|^{k_j}\}$ for
positive integers $k_0, \dots, k_{n-1}$:
$$K_{\mathcal{H}_k}(p, q) = \frac{1}{\pi^n \prod_{a=1}^n \ell_a} \cdot
\frac{\sum_{\nu \in \mathbb{N}^n} E(\nu) t^\nu}
{\left(\prod_{j=2}^n t_j^{k_j} - t_1^{k_1}\right)^2 \prod_{j=2}^n (1 - t_j)^2},
\qquad t = p \odot \overline{q}.$$ -/
theorem bergmanKernel_signatureOneDomain {n : ℕ} [NeZero n] {k : Fin n → ℕ}
    (hk_pos : ∀ j, 0 < k j)
    {p q : EuclideanSpace ℂ (Fin n)} (hp : p ∈ signatureOneDomain k)
    (hq : q ∈ signatureOneDomain k) :
    bergmanKernel volume (signatureOneDomain k) p q =
      (1 / ((Real.pi : ℂ) ^ n * ∏ a : Fin n, (signatureOneDual k a : ℂ))) *
        ((∑' ν : Fin n → ℕ, (signatureOneCoeff k ν : ℂ) * vecPow (sesquiProd p q) ν) /
          ((∏ j ∈ Finset.univ.erase 0, sesquiProd p q j ^ k j - sesquiProd p q 0 ^ k 0) ^ 2 *
            ∏ j ∈ Finset.univ.erase 0, (1 - sesquiProd p q j) ^ 2)) := by
  have hB : IsMonomialPolyhedronMatrix (signatureOneMatrix k) :=
    isMonomialPolyhedronMatrix_signatureOneMatrix hk_pos
  have hdet : 0 < (signatureOneMatrix k).det := by
    rw [det_signatureOneMatrix]; exact_mod_cast hk_pos 0
  rw [← monomialPolyhedron_signatureOneMatrix hk_pos] at hp hq ⊢
  rw [bergmanKernel_monomialPolyhedron hB hdet hp hq, det_signatureOneMatrix, Int.cast_natCast,
    tsum_signatureOneCoeff hk_pos (sesquiProd p q),
    aeval_monomialDenominatorPoly_signatureOneMatrix k (sesquiProd p q)]
  have hL_ne : (∏ a : Fin n, (signatureOneDual k a : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ ↦ Nat.cast_ne_zero.mpr (signatureOneDual_pos hk_pos a).ne'
  have hk0_ne : (k 0 : ℂ) ^ (n - 1) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (hk_pos 0).ne')
  have hpi_ne : (Real.pi : ℂ) ^ n ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  field_simp [hL_ne, hk0_ne, hpi_ne]

end SignatureOne

/-! ### 5. Park–Zhang generalized Hartogs triangles $\mathcal{G}_p$ -/

section ParkZhang

/-- **Park–Zhang Bergman kernel formula** (Proposition 5.24, Eq. (5.25),
part (3)) for the generalized Hartogs triangle
$\mathcal{G}_p = \{z \in \mathbb{C}^n : \|z_1\|^{p_1} < \dots < \|z_n\|^{p_n} < 1\}$ for positive
integers $p_1, \dots, p_n$:
$$K_{\mathcal{G}_p}(p, q) =
\frac{\sum_{\alpha_1 = 0}^{N_1} \cdots \sum_{\alpha_n = 0}^{N_n} \nu(P_1) \cdots \nu(P_n) t^\alpha}
{\pi^n K (1 - t_n)^2 \prod_{j=1}^{n-1} (t_j^{k_{j+1}^{(j)}} - t_{j+1}^{k_j^{(j)}})^2},
\qquad K = \prod_{j=1}^n p_j' = P^{n-1}.$$ -/
theorem bergmanKernel_genHartogsTriangle {n : ℕ} [NeZero n] {expP : Fin n → ℕ}
    (hp_pos : ∀ j, 0 < expP j)
    {p q : EuclideanSpace ℂ (Fin n)} (hp : p ∈ genHartogsTriangle expP)
    (hq : q ∈ genHartogsTriangle expP) :
    bergmanKernel volume (genHartogsTriangle expP) p q =
      (∑ α ∈ Fintype.piFinset (fun j : Fin n ↦ Finset.range ((parkZhangBound expP j).toNat + 1)),
          (∏ j : Fin n, (parkZhangWeight expP j (parkZhangSeq expP α j) : ℂ)) *
            vecPow (sesquiProd p q) α) /
        ((Real.pi : ℂ) ^ n * (∏ j : Fin n, (genHartogsDual expP j : ℂ)) *
          (1 - sesquiProd p q ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩) ^ 2 *
          ∏ j : Fin (n - 1),
            (sesquiProd p q ⟨j.1, Nat.lt_of_lt_pred j.2⟩ ^
                (genHartogsDual expP ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ /
                  Nat.gcd (genHartogsDual expP ⟨j.1, Nat.lt_of_lt_pred j.2⟩)
                    (genHartogsDual expP ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩)) -
              sesquiProd p q ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ ^
                (genHartogsDual expP ⟨j.1, Nat.lt_of_lt_pred j.2⟩ /
                  Nat.gcd (genHartogsDual expP ⟨j.1, Nat.lt_of_lt_pred j.2⟩)
                    (genHartogsDual expP ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩))) ^ 2) := by
  have hB : IsMonomialPolyhedronMatrix (genHartogsMatrix expP) :=
    isMonomialPolyhedronMatrix_genHartogsMatrix hp_pos
  have hP_pos : 0 < genHartogsProd expP := by
    rw [genHartogsProd_def]; exact Finset.prod_pos fun j _ ↦ hp_pos j
  have hΛ_pos : 0 < ∏ j : Fin n, genHartogsPairGcd expP j := Finset.prod_pos fun j _ ↦ by
    rw [genHartogsPairGcd_def]; split_ifs with h
    · exact Nat.gcd_pos_of_pos_left _ (hp_pos j)
    · exact hp_pos j
  have hdet_mul := det_genHartogsMatrix expP
  have hdet : 0 < (genHartogsMatrix expP).det := by
    have h1 : (0 : ℤ) < (genHartogsProd expP : ℤ) := Nat.cast_pos.mpr hP_pos
    rw [← hdet_mul] at h1
    exact pos_of_mul_pos_right h1 (Nat.cast_pos.mpr hΛ_pos).le
  rw [← monomialPolyhedron_genHartogsMatrix hp_pos] at hp hq ⊢
  rw [bergmanKernel_monomialPolyhedron hB hdet hp hq,
    sum_parkZhangWeight_eq_aeval_monomialNumeratorPoly hp_pos (sesquiProd p q)]
  have hK : (∏ j : Fin n, (genHartogsDual expP j : ℂ)) =
      ((genHartogsProd expP : ℂ) ^ (n - 1)) := by
    exact_mod_cast prod_genHartogsDual_eq hp_pos
  have hP_C : (((∏ j : Fin n, genHartogsPairGcd expP j : ℕ) : ℂ) *
      ((genHartogsMatrix expP).det : ℂ)) = (genHartogsProd expP : ℂ) := by
    exact_mod_cast hdet_mul
  have hden_eq : (Real.pi : ℂ) ^ n * (∏ j : Fin n, (genHartogsDual expP j : ℂ)) *
      (1 - sesquiProd p q ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩) ^ 2 *
      (∏ j : Fin (n - 1),
        (sesquiProd p q ⟨j.1, Nat.lt_of_lt_pred j.2⟩ ^
            (genHartogsDual expP ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ /
              Nat.gcd (genHartogsDual expP ⟨j.1, Nat.lt_of_lt_pred j.2⟩)
                (genHartogsDual expP ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩)) -
          sesquiProd p q ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ ^
            (genHartogsDual expP ⟨j.1, Nat.lt_of_lt_pred j.2⟩ /
              Nat.gcd (genHartogsDual expP ⟨j.1, Nat.lt_of_lt_pred j.2⟩)
                (genHartogsDual expP ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩))) ^ 2) =
      (Real.pi : ℂ) ^ n *
      (((∏ j : Fin n, genHartogsPairGcd expP j : ℕ) : ℂ) ^ (n - 1) *
        ((genHartogsMatrix expP).det : ℂ) ^ (n - 1)) *
      MvPolynomial.aeval (sesquiProd p q) (monomialDenominatorPoly (genHartogsMatrix expP)) := by
    rw [hK, ← hP_C, mul_pow, aeval_monomialDenominatorPoly_genHartogsMatrix hp_pos (sesquiProd p q)]
    ring
  rw [hden_eq]
  have hΛ_ne : (((∏ j : Fin n, genHartogsPairGcd expP j : ℕ) : ℂ) ^ (n - 1)) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr hΛ_pos.ne')
  have hdet_ne : ((genHartogsMatrix expP).det : ℂ) ^ (n - 1) ≠ 0 :=
    pow_ne_zero _ (Int.cast_ne_zero.mpr hdet.ne')
  have hpi_ne : (Real.pi : ℂ) ^ n ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hden_ne : MvPolynomial.aeval (sesquiProd p q)
      (monomialDenominatorPoly (genHartogsMatrix expP)) ≠ 0 :=
    aeval_monomialDenominatorPoly_sesquiProd_ne_zero hp hq
  field_simp [hΛ_ne, hdet_ne, hpi_ne, hden_ne]

end ParkZhang

end Papers.arxiv_2308_05834
