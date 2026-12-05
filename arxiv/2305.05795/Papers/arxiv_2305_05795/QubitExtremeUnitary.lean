module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Miller S. T. da Silva, "On the
   Extremality of the Tensor Product of Quantum Channels", arXiv:2305.05795 (v1),
   https://arxiv.org/abs/2305.05795. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05795.ExtremeCharacterizations

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Qubit Extreme UCPT Channels are Unitary (Watrous Theorem 4.23)

Formalizes Watrous Theorem 4.23 cited in Section 3.3 of `arXiv:2305.05795v1`: when $\dim X = 2$,
every extreme point of $UCPT(X)$ has Choi rank $1$ and is implemented by a unitary operator
$\mathcal{U}(X) = U X U^\dagger$.

## Main declarations

- `exists_unitary_of_mem_extremePoints_ucptEndSet_card_two`: Watrous Theorem 4.23.

## Source correspondence

Corresponds to
`on_the_extremality_of_the_tensor_product_of_quantum_channels.tex`
(`arXiv:2305.05795v1`), Section 3.3 (citing Watrous Theorem 4.23):
- `exists_unitary_of_mem_extremePoints_ucptEndSet_card_two`.
-/

namespace Papers.arxiv_2305_05795

open scoped Matrix ComplexOrder Kronecker

/-! ### Qubit extreme UCPT channels are unitary (Watrous Theorem 4.23) -/

/-- Watrous Theorem 4.23 (Section 3.3 of `arXiv:2305.05795v1`): when $\dim X = 2$, every
extreme point of $UCPT(X)$ is a unitary channel $\mathcal{U}(X) = U X U^\dagger$ for some
unitary operator $U$. -/
public theorem exists_unitary_of_mem_extremePoints_ucptEndSet_card_two {n : Type*}
    [Fintype n] [DecidableEq n]
    (hn : Fintype.card n = 2)
    {Φ : CStarMatrix n n ℂ →L[ℂ] CStarMatrix n n ℂ}
    (hΦ : Φ ∈ (ucptEndSet n).extremePoints ℝ) :
    ∃ U : CStarMatrix n n ℂ,
      CStarMatrix.ofMatrix.symm U ∈ Matrix.unitaryGroup n ℂ ∧
      ∀ X : CStarMatrix n n ℂ, Φ X = U * X * U.conjTranspose := by
  have hΦ_mem : Φ ∈ ucptEndSet n := hΦ.1
  obtain ⟨ψ, hψ_eq, hψ1⟩ := hΦ_mem.1
  have h1 : Φ 1 = 1 := (congrFun (congrArg DFunLike.coe hψ_eq) 1).symm.trans hψ1
  obtain ⟨φ, hφ_eq⟩ := hΦ_mem.2
  let r : ℕ := choiRank φ.toCP
  obtain ⟨E, hE_li, hφ_kraus⟩ := exists_linearIndependent_schrodingerKraus φ.toCP
  have hE_eq : Φ.toLinearMap = (CStarMatrix.schrodingerKrausMap E).toLinearMap :=
    hφ_eq.symm.trans (congrArg CompletelyPositiveMap.toLinearMap hφ_kraus)
  have hli_pairs := (mem_extremePoints_ucptEndSet_iff hΦ_mem hE_li hE_eq).mp hΦ
  let eN : n ≃ Fin 2 := Fintype.equivFinOfCardEq hn
  let a₀ : n := eN.symm 0
  let a₁ : n := eN.symm 1
  have ha01 : a₀ ≠ a₁ := by
    intro h
    have := congrArg eN h
    simp [a₀, a₁] at this
  have ha_cases : ∀ a : n, a = a₀ ∨ a = a₁ := by
    intro a
    have hfin : eN a = 0 ∨ eN a = 1 := by generalize hx : eN a = x; fin_cases x <;> simp
    rcases hfin with h0 | h1'
    · left; exact eN.injective (by simp [a₀, h0])
    · right; exact eN.injective (by simp [a₁, h1'])
  have hr_ne_zero : r ≠ 0 := by
    intro hr0
    have hΦ1_zero : Φ 1 = 0 := by
      have h0 := congrFun (congrArg DFunLike.coe hE_eq) (1 : CStarMatrix n n ℂ)
      change Φ 1 = ∑ s : Fin r, E s * 1 * (E s).conjTranspose at h0
      rw [h0]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      exact Fin.elim0 (hr0 ▸ s)
    rw [hΦ1_zero] at h1
    have h00 := congrArg (fun M : CStarMatrix n n ℂ ↦ M a₀ a₀) h1
    simp at h00
  have hr_le_two : r ≤ 2 := by
    let trDiff : (CStarMatrix n n ℂ × CStarMatrix n n ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun P ↦ CStarMatrix.trace P.1 - CStarMatrix.trace P.2
        map_add' := fun P Q ↦ by simp [CStarMatrix.trace_add]; ring
        map_smul' := fun c P ↦ by simp; ring }
    have hrange_ker :
        Submodule.span ℂ
          (Set.range fun p : Fin r × Fin r ↦
            ((E p.1).conjTranspose * E p.2, E p.2 * (E p.1).conjTranspose)) ≤
          LinearMap.ker trDiff := by
      rw [Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, trDiff, LinearMap.coe_mk, AddHom.coe_mk,
        sub_eq_zero]
      exact CStarMatrix.trace_mul_comm _ _
    have hker_ne_top : LinearMap.ker trDiff ≠ ⊤ := by
      intro htop
      have hmem : ((1 : CStarMatrix n n ℂ), (0 : CStarMatrix n n ℂ)) ∈ LinearMap.ker trDiff := by
        rw [htop]; trivial
      simp only [LinearMap.mem_ker, trDiff, LinearMap.coe_mk, AddHom.coe_mk,
        CStarMatrix.trace_zero, sub_zero, CStarMatrix.trace_one, hn, Nat.cast_ofNat] at hmem
      norm_num at hmem
    have hfinrank_total :
        Module.finrank ℂ (CStarMatrix n n ℂ × CStarMatrix n n ℂ) = 8 := by
      rw [Module.finrank_prod, LinearEquiv.finrank_eq (hsToEuclidean n n), finrank_euclideanSpace,
        Fintype.card_prod, hn]
    have hfinrank_ker : Module.finrank ℂ (LinearMap.ker trDiff) ≤ 7 := by
      have hlt := Submodule.finrank_lt hker_ne_top
      omega
    have hfinrank_span :
        Module.finrank ℂ
          (Submodule.span ℂ
            (Set.range fun p : Fin r × Fin r ↦
              ((E p.1).conjTranspose * E p.2, E p.2 * (E p.1).conjTranspose))) = r * r := by
      rw [finrank_span_eq_card hli_pairs, Fintype.card_prod, Fintype.card_fin]
    have hle := Submodule.finrank_mono hrange_ker
    rw [hfinrank_span] at hle
    have hsq : r * r ≤ 7 := hle.trans hfinrank_ker
    nlinarith
  have hr_ne_two : r ≠ 2 := by
    intro hr2
    have hsum_tp : ∑ s : Fin r, (E s).conjTranspose * E s = 1 := by
      have htp := (mem_cptSet_iff_mem_cpSet_and_isTracePreserving.mp hΦ_mem.2).2
      rw [hE_eq] at htp
      exact (QuantumInformation.isTracePreserving_schrodingerKrausMap_iff E).mp htp
    have hsum_un : ∑ s : Fin r, E s * (E s).conjTranspose = 1 := by
      have hE1 : Φ 1 = ∑ s : Fin r, E s * 1 * (E s).conjTranspose :=
        congrFun (congrArg DFunLike.coe hE_eq) 1
      rw [h1] at hE1
      simpa using hE1.symm
    let i₀ : Fin r := ⟨0, by omega⟩
    let i₁ : Fin r := ⟨1, by omega⟩
    have hi01 : i₀ ≠ i₁ := by simp [Fin.ext_iff, i₀, i₁]
    have hi_cases : ∀ s : Fin r, s = i₀ ∨ s = i₁ := by
      intro s
      rcases s with ⟨v, hv⟩
      have hv2 : v = 0 ∨ v = 1 := by omega
      rcases hv2 with rfl | rfl
      · left; rfl
      · right; rfl
    let E₀ : Matrix n n ℂ := CStarMatrix.ofMatrix.symm (E i₀)
    let E₁ : Matrix n n ℂ := CStarMatrix.ofMatrix.symm (E i₁)
    have hE01_tp : E₀ᴴ * E₀ + E₁ᴴ * E₁ = 1 := by
      have h := congrArg CStarMatrix.ofMatrix.symm hsum_tp
      have hsum_eq : CStarMatrix.ofMatrix.symm (∑ s : Fin r, (E s).conjTranspose * E s) =
          ∑ s : Fin r, CStarMatrix.ofMatrix.symm ((E s).conjTranspose * E s) := by
        ext i j
        simp only [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.sum_apply, Matrix.sum_apply]
      have hsum2 : (∑ s : Fin r, CStarMatrix.ofMatrix.symm ((E s).conjTranspose * E s)) =
          E₀ᴴ * E₀ + E₁ᴴ * E₁ := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
          ← Finset.add_sum_erase (Finset.univ.erase i₀) _
            (Finset.mem_erase.mpr ⟨Ne.symm hi01, Finset.mem_univ i₁⟩)]
        have hrest : ∑ s ∈ (Finset.univ.erase i₀).erase i₁,
            CStarMatrix.ofMatrix.symm ((E s).conjTranspose * E s) = 0 := by
          refine Finset.sum_eq_zero fun s hs ↦ ?_
          rw [Finset.mem_erase, Finset.mem_erase] at hs
          rcases hi_cases s with rfl | rfl
          · exact absurd rfl hs.2.1
          · exact absurd rfl hs.1
        rw [hrest, add_zero]
        rfl
      rw [hsum_eq, hsum2] at h
      exact h
    have hE01_un : E₀ * E₀ᴴ + E₁ * E₁ᴴ = 1 := by
      have h := congrArg CStarMatrix.ofMatrix.symm hsum_un
      have hsum_eq : CStarMatrix.ofMatrix.symm (∑ s : Fin r, E s * (E s).conjTranspose) =
          ∑ s : Fin r, CStarMatrix.ofMatrix.symm (E s * (E s).conjTranspose) := by
        ext i j
        simp only [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.sum_apply, Matrix.sum_apply]
      have hsum2 : (∑ s : Fin r, CStarMatrix.ofMatrix.symm (E s * (E s).conjTranspose)) =
          E₀ * E₀ᴴ + E₁ * E₁ᴴ := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
          ← Finset.add_sum_erase (Finset.univ.erase i₀) _
            (Finset.mem_erase.mpr ⟨Ne.symm hi01, Finset.mem_univ i₁⟩)]
        have hrest : ∑ s ∈ (Finset.univ.erase i₀).erase i₁,
            CStarMatrix.ofMatrix.symm (E s * (E s).conjTranspose) = 0 := by
          refine Finset.sum_eq_zero fun s hs ↦ ?_
          rw [Finset.mem_erase, Finset.mem_erase] at hs
          rcases hi_cases s with rfl | rfl
          · exact absurd rfl hs.2.1
          · exact absurd rfl hs.1
        rw [hrest, add_zero]
        rfl
      rw [hsum_eq, hsum2] at h
      exact h
    let H : Matrix n n ℂ := E₀ᴴ * E₀
    have hH : H.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self E₀
    let U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
    have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    have hstar_U_mul : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    let μ : n → ℝ := hH.eigenvalues
    let Dμ : Matrix n n ℂ := Matrix.diagonal fun a ↦ ((μ a : ℝ) : ℂ)
    have hH_spec : H = U * Dμ * star U := by
      simpa [U, Dμ, Unitary.conjStarAlgAut_apply, Function.comp_def] using hH.spectral_theorem
    by_cases hμ_eq : μ a₀ = μ a₁
    · have hH_scalar : H = ((μ a₀ : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
        have hDμ : Dμ = ((μ a₀ : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
          ext a b
          by_cases hab : a = b
          · subst hab
            rcases ha_cases a with rfl | rfl <;> simp [Dμ, hμ_eq]
          · simp [Dμ, hab]
        rw [hH_spec, hDμ, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_mul]
      have hμ0_ne : μ a₀ ≠ 0 := by
        intro hμ0
        rw [hμ0, Complex.ofReal_zero, zero_smul] at hH_scalar
        have hE0_zero : E₀ = 0 := by
          ext j k
          have hk : (E₀ᴴ * E₀) k k = 0 := by rw [show E₀ᴴ * E₀ = H from rfl, hH_scalar]; simp
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hk
          have hnonneg : ∀ r ∈ (Finset.univ : Finset n), 0 ≤ (star (E₀ r k) * E₀ r k).re :=
            fun r _ ↦ by
              simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
                neg_mul, sub_neg_eq_add]
              nlinarith [sq_nonneg (E₀ r k).re, sq_nonneg (E₀ r k).im]
          have hre0 : (∑ r : n, star (E₀ r k) * E₀ r k).re = 0 := by rw [hk]; rfl
          rw [Complex.re_sum] at hre0
          have hj := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hre0 j (Finset.mem_univ j)
          simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul,
            sub_neg_eq_add] at hj
          refine Complex.ext ?_ ?_
          · simp only [Matrix.zero_apply, Complex.zero_re]
            nlinarith [sq_nonneg (E₀ j k).re, sq_nonneg (E₀ j k).im]
          · simp only [Matrix.zero_apply, Complex.zero_im]
            nlinarith [sq_nonneg (E₀ j k).re, sq_nonneg (E₀ j k).im]
        have hEi₀_zero : E i₀ = 0 := CStarMatrix.ofMatrix.symm.injective hE0_zero
        exact hE_li.ne_zero i₀ hEi₀_zero
      have hE0_un : E₀ * E₀ᴴ = ((μ a₀ : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
        have hleft : (((μ a₀)⁻¹ : ℝ) : ℂ) • E₀ᴴ * E₀ = 1 := by
          rw [Matrix.smul_mul, show E₀ᴴ * E₀ = H from rfl, hH_scalar, smul_smul]
          have hinv : (((μ a₀)⁻¹ : ℝ) : ℂ) * ((μ a₀ : ℝ) : ℂ) = 1 := by
            exact_mod_cast inv_mul_cancel₀ hμ0_ne
          rw [hinv, one_smul]
        have hdet_unit : IsUnit E₀.det := isUnit_iff_exists_inv.mpr
          ⟨((((μ a₀)⁻¹ : ℝ) : ℂ) • E₀ᴴ).det,
           by rw [← Matrix.det_mul, Matrix.det_mul_comm, hleft, Matrix.det_one]⟩
        have hiff := Matrix.isUnit_iff_isUnit_det E₀
        have hu : IsUnit E₀ := hiff.mpr hdet_unit
        have hright : E₀ * ((((μ a₀)⁻¹ : ℝ) : ℂ) • E₀ᴴ) = 1 := hu.mul_right_cancel <| by
          rw [Matrix.mul_assoc, hleft, Matrix.mul_one, Matrix.one_mul]
        calc E₀ * E₀ᴴ = ((μ a₀ : ℝ) : ℂ) • (E₀ * ((((μ a₀)⁻¹ : ℝ) : ℂ) • E₀ᴴ)) := by
              rw [Matrix.mul_smul, smul_smul]
              have hinv : ((μ a₀ : ℝ) : ℂ) * (((μ a₀)⁻¹ : ℝ) : ℂ) = 1 := by
                exact_mod_cast mul_inv_cancel₀ hμ0_ne
              rw [hinv, one_smul]
          _ = ((μ a₀ : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by rw [hright]
      have hE1_tp : E₁ᴴ * E₁ = ((1 - μ a₀ : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
        have h1' : E₁ᴴ * E₁ = 1 - H := eq_sub_of_add_eq' hE01_tp
        rw [h1', hH_scalar, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
      have hE1_un : E₁ * E₁ᴴ = ((1 - μ a₀ : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
        have h1' : E₁ * E₁ᴴ = 1 - E₀ * E₀ᴴ := eq_sub_of_add_eq' hE01_un
        rw [h1', hE0_un, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
      let g : Fin r × Fin r → ℂ := fun p ↦
        if p = (i₀, i₀) then ((1 - μ a₀ : ℝ) : ℂ)
        else if p = (i₁, i₁) then -((μ a₀ : ℝ) : ℂ)
        else 0
      have hg_comb : ∑ p : Fin r × Fin r,
          g p • ((E p.1).conjTranspose * E p.2, E p.2 * (E p.1).conjTranspose) = 0 := by
        have hp01 : (i₀, i₀) ≠ (i₁, i₁) := fun h ↦ hi01 (Prod.mk.inj h).1
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (i₀, i₀)),
          ← Finset.add_sum_erase (Finset.univ.erase (i₀, i₀)) _
            (Finset.mem_erase.mpr ⟨Ne.symm hp01, Finset.mem_univ (i₁, i₁)⟩)]
        have hrest : ∑ p ∈ (Finset.univ.erase (i₀, i₀)).erase (i₁, i₁),
            g p • ((E p.1).conjTranspose * E p.2, E p.2 * (E p.1).conjTranspose) = 0 := by
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          rw [Finset.mem_erase, Finset.mem_erase] at hp
          simp [g, hp.2.1, hp.1]
        rw [hrest, add_zero]
        simp only [g, ↓reduceIte, Ne.symm hp01]
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_add, Prod.fst_zero]
          apply CStarMatrix.ofMatrix.symm.injective
          change ((1 - μ a₀ : ℝ) : ℂ) • H + (-((μ a₀ : ℝ) : ℂ)) • (E₁ᴴ * E₁) = 0
          rw [hH_scalar, hE1_tp, smul_smul, smul_smul, ← add_smul]
          have hzero : ((1 - μ a₀ : ℝ) : ℂ) * ((μ a₀ : ℝ) : ℂ) +
              (-((μ a₀ : ℝ) : ℂ)) * ((1 - μ a₀ : ℝ) : ℂ) = 0 := by ring
          rw [hzero, zero_smul]
        · simp only [Prod.snd_add, Prod.snd_zero]
          apply CStarMatrix.ofMatrix.symm.injective
          change ((1 - μ a₀ : ℝ) : ℂ) • (E₀ * E₀ᴴ) + (-((μ a₀ : ℝ) : ℂ)) • (E₁ * E₁ᴴ) = 0
          rw [hE0_un, hE1_un, smul_smul, smul_smul, ← add_smul]
          have hzero : ((1 - μ a₀ : ℝ) : ℂ) * ((μ a₀ : ℝ) : ℂ) +
              (-((μ a₀ : ℝ) : ℂ)) * ((1 - μ a₀ : ℝ) : ℂ) = 0 := by ring
          rw [hzero, zero_smul]
      have hg_zero := Fintype.linearIndependent_iff.mp hli_pairs g hg_comb (i₁, i₁)
      have hp01 : (i₁, i₁) ≠ (i₀, i₀) := fun h ↦ hi01 (Prod.mk.inj h).1.symm
      simp only [g, hp01, ↓reduceIte, neg_eq_zero, Complex.ofReal_eq_zero] at hg_zero
      exact hμ0_ne hg_zero
    · let K : Matrix n n ℂ := E₀ * E₀ᴴ
      have hK : K.IsHermitian := Matrix.isHermitian_mul_conjTranspose_self E₀
      let V : Matrix n n ℂ := (hK.eigenvectorUnitary : Matrix n n ℂ)
      have hV_mul : V * star V = 1 := Unitary.coe_mul_star_self hK.eigenvectorUnitary
      have hstar_V_mul : star V * V = 1 := Unitary.coe_star_mul_self hK.eigenvectorUnitary
      let ν : n → ℝ := hK.eigenvalues
      let Dν : Matrix n n ℂ := Matrix.diagonal fun b ↦ ((ν b : ℝ) : ℂ)
      have hK_spec : K = V * Dν * star V := by
        simpa [V, Dν, Unitary.conjStarAlgAut_apply, Function.comp_def] using hK.spectral_theorem
      have hstar_U_herm : (star U)ᴴ = U := by
        ext i j; simp [Matrix.conjTranspose_apply, Matrix.star_apply]
      have hstar_V_herm : (star V)ᴴ = V := by
        ext i j; simp [Matrix.conjTranspose_apply, Matrix.star_apply]
      let A₀ : Matrix n n ℂ := star V * E₀ * U
      let A₁ : Matrix n n ℂ := star V * E₁ * U
      have hA0_tp : A₀ᴴ * A₀ = Dμ := by
        calc (star V * E₀ * U)ᴴ * (star V * E₀ * U)
            = Uᴴ * (E₀ᴴ * (star V)ᴴ) * (star V * E₀ * U) := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = star U * (E₀ᴴ * (V * star V) * E₀) * U := by
              rw [hstar_V_herm, ← Matrix.star_eq_conjTranspose]
              simp only [Matrix.mul_assoc]
          _ = star U * (U * Dμ * star U) * U := by
              rw [hV_mul, Matrix.mul_one, show E₀ᴴ * E₀ = H from rfl, hH_spec]
          _ = (star U * U) * Dμ * (star U * U) := by simp only [Matrix.mul_assoc]
          _ = Dμ := by rw [hstar_U_mul, Matrix.one_mul, Matrix.mul_one]
      have hA0_un : A₀ * A₀ᴴ = Dν := by
        calc (star V * E₀ * U) * (star V * E₀ * U)ᴴ
            = (star V * E₀ * U) * (Uᴴ * (E₀ᴴ * (star V)ᴴ)) := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = star V * (E₀ * (U * star U) * E₀ᴴ) * V := by
              rw [hstar_V_herm, ← Matrix.star_eq_conjTranspose]
              simp only [Matrix.mul_assoc]
          _ = star V * (V * Dν * star V) * V := by
              rw [hU_mul, Matrix.mul_one, show E₀ * E₀ᴴ = K from rfl, hK_spec]
          _ = (star V * V) * Dν * (star V * V) := by simp only [Matrix.mul_assoc]
          _ = Dν := by rw [hstar_V_mul, Matrix.one_mul, Matrix.mul_one]
      have hA1_tp : A₁ᴴ * A₁ = 1 - Dμ := by
        have h1' : E₁ᴴ * E₁ = 1 - H := eq_sub_of_add_eq' hE01_tp
        calc (star V * E₁ * U)ᴴ * (star V * E₁ * U)
            = Uᴴ * (E₁ᴴ * (star V)ᴴ) * (star V * E₁ * U) := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = star U * (E₁ᴴ * (V * star V) * E₁) * U := by
              rw [hstar_V_herm, ← Matrix.star_eq_conjTranspose]
              simp only [Matrix.mul_assoc]
          _ = star U * (1 - H) * U := by rw [hV_mul, Matrix.mul_one, h1']
          _ = star U * U - star U * (U * Dμ * star U) * U := by
              rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hH_spec]
          _ = 1 - Dμ := by
              have h2 : star U * (U * Dμ * star U) * U = Dμ := by
                calc star U * (U * Dμ * star U) * U
                    = (star U * U) * Dμ * (star U * U) := by simp only [Matrix.mul_assoc]
                  _ = Dμ := by rw [hstar_U_mul, Matrix.one_mul, Matrix.mul_one]
              rw [hstar_U_mul, h2]
      have hA1_un : A₁ * A₁ᴴ = 1 - Dν := by
        have h1' : E₁ * E₁ᴴ = 1 - K := eq_sub_of_add_eq' hE01_un
        calc (star V * E₁ * U) * (star V * E₁ * U)ᴴ
            = (star V * E₁ * U) * (Uᴴ * (E₁ᴴ * (star V)ᴴ)) := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = star V * (E₁ * (U * star U) * E₁ᴴ) * V := by
              rw [hstar_V_herm, ← Matrix.star_eq_conjTranspose]
              simp only [Matrix.mul_assoc]
          _ = star V * (1 - K) * V := by rw [hU_mul, Matrix.mul_one, h1']
          _ = star V * V - star V * (V * Dν * star V) * V := by
              rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hK_spec]
          _ = 1 - Dν := by
              have h2 : star V * (V * Dν * star V) * V = Dν := by
                calc star V * (V * Dν * star V) * V
                    = (star V * V) * Dν * (star V * V) := by simp only [Matrix.mul_assoc]
                  _ = Dν := by rw [hstar_V_mul, Matrix.one_mul, Matrix.mul_one]
              rw [hstar_V_mul, h2]
      have hA_zero_of_ne (b a : n) (hne : ν b ≠ μ a) : A₀ b a = 0 ∧ A₁ b a = 0 := by
        have hdiffC : (((ν b - μ a : ℝ) : ℂ)) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne)
        have h0 : A₀ b a = 0 := by
          have hassoc := congrFun (congrFun (Matrix.mul_assoc A₀ A₀ᴴ A₀) b) a
          rw [hA0_un, hA0_tp] at hassoc
          simp only [Dν, Dμ, Matrix.mul_diagonal, Matrix.diagonal_mul] at hassoc
          have hsub : (((ν b - μ a : ℝ) : ℂ)) * A₀ b a = 0 := by
            push_cast
            linear_combination hassoc
          exact (mul_eq_zero.mp hsub).resolve_left hdiffC
        have h1' : A₁ b a = 0 := by
          have hassoc := congrFun (congrFun (Matrix.mul_assoc A₁ A₁ᴴ A₁) b) a
          rw [hA1_un, hA1_tp] at hassoc
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Dν, Dμ, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.sub_apply] at hassoc
          have hsub : (((ν b - μ a : ℝ) : ℂ)) * A₁ b a = 0 := by
            push_cast
            linear_combination -hassoc
          exact (mul_eq_zero.mp hsub).resolve_left hdiffC
        exact ⟨h0, h1'⟩
      have hcol_nonzero (a : n) : ∃ b : n, ν b = μ a := by
        by_contra hall
        push Not at hall
        have hsum_idA : A₀ᴴ * A₀ + A₁ᴴ * A₁ = 1 := by rw [hA0_tp, hA1_tp, add_sub_cancel]
        have haa := congrFun (congrFun hsum_idA a) a
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.one_apply_eq] at haa
        have hz : ∑ b : n, (star (A₀ b a) * A₀ b a + star (A₁ b a) * A₁ b a) = 0 := by
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          obtain ⟨h0, h1'⟩ := hA_zero_of_ne b a (hall b)
          simp [h0, h1']
        rw [← Finset.sum_add_distrib, hz] at haa
        exact zero_ne_one haa
      have hν_ne : ν a₀ ≠ ν a₁ := by
        intro hν_eq
        obtain ⟨b₀, hb₀⟩ := hcol_nonzero a₀
        obtain ⟨b₁, hb₁⟩ := hcol_nonzero a₁
        have hb0_eq : ν b₀ = ν a₀ := by rcases ha_cases b₀ with rfl | rfl <;> simp [hν_eq]
        have hb1_eq : ν b₁ = ν a₀ := by rcases ha_cases b₁ with rfl | rfl <;> simp [hν_eq]
        exact hμ_eq (hb₀.symm.trans (hb0_eq.trans (hb1_eq.symm.trans hb₁)))
      have hbij : ∀ a : n, ∃ b : n, ν b = μ a ∧ ∀ b' : n, b' ≠ b → ν b' ≠ μ a := by
        intro a
        obtain ⟨b, hb⟩ := hcol_nonzero a
        refine ⟨b, hb, fun b' hb' hμb' ↦ ?_⟩
        rcases ha_cases b with rfl | rfl <;> rcases ha_cases b' with rfl | rfl
        · exact hb' rfl
        · exact hν_ne (hb.trans hμb'.symm)
        · exact hν_ne (hμb'.trans hb.symm)
        · exact hb' rfl
      obtain ⟨b₀, hb₀, hb₀_uniq⟩ := hbij a₀
      obtain ⟨b₁, hb₁, hb₁_uniq⟩ := hbij a₁
      have hb01 : b₀ ≠ b₁ := fun h ↦ hμ_eq (hb₀.symm.trans (h ▸ hb₁))
      let As : Fin 2 → Matrix n n ℂ := ![A₀, A₁]
      have hAs_diag_tp (s t : Fin 2) (a a' : n) (haa' : a ≠ a') :
          ((As s)ᴴ * As t) a a' = 0 := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        have hvanish : As s b a = 0 ∨ As t b a' = 0 := by
          rcases ha_cases a with rfl | rfl <;> rcases ha_cases a' with rfl | rfl
          · exact absurd rfl haa'
          · by_cases hbb0 : b = b₀
            · subst b
              have hne1 : ν b₀ ≠ μ a₁ := hb₁_uniq b₀ hb01
              right
              fin_cases t <;> simp [As, (hA_zero_of_ne b₀ a₁ hne1).1, (hA_zero_of_ne b₀ a₁ hne1).2]
            · have hne0 : ν b ≠ μ a₀ := hb₀_uniq b hbb0
              left
              fin_cases s <;> simp [As, (hA_zero_of_ne b a₀ hne0).1, (hA_zero_of_ne b a₀ hne0).2]
          · by_cases hbb1 : b = b₁
            · subst b
              have hne0 : ν b₁ ≠ μ a₀ := hb₀_uniq b₁ (Ne.symm hb01)
              right
              fin_cases t <;> simp [As, (hA_zero_of_ne b₁ a₀ hne0).1, (hA_zero_of_ne b₁ a₀ hne0).2]
            · have hne1 : ν b ≠ μ a₁ := hb₁_uniq b hbb1
              left
              fin_cases s <;> simp [As, (hA_zero_of_ne b a₁ hne1).1, (hA_zero_of_ne b a₁ hne1).2]
          · exact absurd rfl haa'
        rcases hvanish with hs0 | ht0
        · simp [hs0]
        · simp [ht0]
      have hAs_diag_un (s t : Fin 2) (b b' : n) (hbb' : b ≠ b') :
          (As t * (As s)ᴴ) b b' = 0 := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        have hvanish : As t b a = 0 ∨ As s b' a = 0 := by
          rcases ha_cases a with rfl | rfl
          · by_cases hbb0 : b = b₀
            · subst b
              have hne : ν b' ≠ μ a₀ := hb₀_uniq b' (Ne.symm hbb')
              right
              fin_cases s <;> simp [As, (hA_zero_of_ne b' a₀ hne).1, (hA_zero_of_ne b' a₀ hne).2]
            · have hne : ν b ≠ μ a₀ := hb₀_uniq b hbb0
              left
              fin_cases t <;> simp [As, (hA_zero_of_ne b a₀ hne).1, (hA_zero_of_ne b a₀ hne).2]
          · by_cases hbb1 : b = b₁
            · subst b
              have hne : ν b' ≠ μ a₁ := hb₁_uniq b' (Ne.symm hbb')
              right
              fin_cases s <;> simp [As, (hA_zero_of_ne b' a₁ hne).1, (hA_zero_of_ne b' a₁ hne).2]
            · have hne : ν b ≠ μ a₁ := hb₁_uniq b hbb1
              left
              fin_cases t <;> simp [As, (hA_zero_of_ne b a₁ hne).1, (hA_zero_of_ne b a₁ hne).2]
        rcases hvanish with ht0 | hs0
        · simp [ht0]
        · simp [hs0]
      let Wdiag : Submodule ℂ (Matrix n n ℂ × Matrix n n ℂ) :=
        { carrier := {P | (∀ a a', a ≠ a' → P.1 a a' = 0) ∧
            (∀ b b', b ≠ b' → P.2 b b' = 0) ∧ Matrix.trace P.1 = Matrix.trace P.2}
          zero_mem' := ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, rfl⟩
          add_mem' := fun {P Q} hP hQ ↦ ⟨fun a a' h ↦ by simp [hP.1 a a' h, hQ.1 a a' h],
            fun b b' h ↦ by simp [hP.2.1 b b' h, hQ.2.1 b b' h],
            by simp [Matrix.trace_add, hP.2.2, hQ.2.2]⟩
          smul_mem' := fun c {P} hP ↦ ⟨fun a a' h ↦ by simp [hP.1 a a' h],
            fun b b' h ↦ by simp [hP.2.1 b b' h],
            by simp [Matrix.trace_smul, hP.2.2]⟩ }
      let g : Fin 2 × Fin 2 → Matrix n n ℂ × Matrix n n ℂ :=
        fun p ↦ ((As p.1)ᴴ * As p.2, As p.2 * (As p.1)ᴴ)
      have hg_mem (p : Fin 2 × Fin 2) : g p ∈ Wdiag :=
        ⟨hAs_diag_tp p.1 p.2, hAs_diag_un p.1 p.2, Matrix.trace_mul_comm _ _⟩
      have hg_li : LinearIndependent ℂ g := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        let eR : Fin 2 ≃ Fin r := finCongr hr2.symm
        let c' : Fin r × Fin r → ℂ := fun q ↦ c (eR.symm q.1, eR.symm q.2)
        have hc' : ∑ q : Fin r × Fin r,
            c' q • ((E q.1).conjTranspose * E q.2, E q.2 * (E q.1).conjTranspose) = 0 := by
          have hEs (s : Fin 2) : CStarMatrix.ofMatrix.symm (E (eR s)) = V * As s * star U := by
            have hAs_eq : As s = star V * CStarMatrix.ofMatrix.symm (E (eR s)) * U := by
              fin_cases s <;> rfl
            calc CStarMatrix.ofMatrix.symm (E (eR s))
                = (V * star V) * CStarMatrix.ofMatrix.symm (E (eR s)) * (U * star U) := by
                  rw [hV_mul, hU_mul, Matrix.one_mul, Matrix.mul_one]
              _ = V * (star V * CStarMatrix.ofMatrix.symm (E (eR s)) * U) * star U := by
                  simp only [Matrix.mul_assoc]
              _ = V * As s * star U := by rw [← hAs_eq]
          have hpair (s t : Fin 2) :
              (CStarMatrix.ofMatrix.symm ((E (eR s)).conjTranspose * E (eR t)),
               CStarMatrix.ofMatrix.symm (E (eR t) * (E (eR s)).conjTranspose)) =
              (U * ((As s)ᴴ * As t) * star U, V * (As t * (As s)ᴴ) * star V) := by
            ext1
            · change (CStarMatrix.ofMatrix.symm (E (eR s)))ᴴ *
                  CStarMatrix.ofMatrix.symm (E (eR t)) =
                U * ((As s)ᴴ * As t) * star U
              rw [hEs s, hEs t]
              simp only [← Matrix.star_eq_conjTranspose, star_mul, star_star, Matrix.mul_assoc]
              have hV1 : star V * (V * (As t * star U)) = As t * star U := by
                rw [← Matrix.mul_assoc, hstar_V_mul, Matrix.one_mul]
              rw [hV1]
            · change CStarMatrix.ofMatrix.symm (E (eR t)) *
                  (CStarMatrix.ofMatrix.symm (E (eR s)))ᴴ =
                V * (As t * (As s)ᴴ) * star V
              rw [hEs s, hEs t]
              simp only [← Matrix.star_eq_conjTranspose, star_mul, star_star, Matrix.mul_assoc]
              have hU1 : star U * (U * (star (As s) * star V)) = star (As s) * star V := by
                rw [← Matrix.mul_assoc, hstar_U_mul, Matrix.one_mul]
              rw [hU1]
          have hsum_equiv :
              (∑ q : Fin r × Fin r,
                c' q • ((E q.1).conjTranspose * E q.2, E q.2 * (E q.1).conjTranspose)) =
              ∑ p : Fin 2 × Fin 2,
                c p • ((E (eR p.1)).conjTranspose * E (eR p.2),
                  E (eR p.2) * (E (eR p.1)).conjTranspose) := by
            refine (Equiv.sum_comp (Equiv.prodCongr eR eR) fun q ↦
              c' q • ((E q.1).conjTranspose * E q.2, E q.2 * (E q.1).conjTranspose)).symm.trans ?_
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            simp [c']
          rw [hsum_equiv]
          refine Prod.ext ?_ ?_
          · simp only [Prod.fst_sum, Prod.smul_fst, Prod.fst_zero]
            apply CStarMatrix.ofMatrix.symm.injective
            have hc1 := congrArg Prod.fst hc
            simp only [Prod.fst_sum, Prod.smul_fst, Prod.fst_zero, g] at hc1
            have hconj := congrArg (fun M : Matrix n n ℂ ↦ U * M * star U) hc1
            simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_zero, Matrix.zero_mul] at hconj
            refine Eq.trans ?_ hconj
            have hsymm_sum :
                CStarMatrix.ofMatrix.symm (∑ p : Fin 2 × Fin 2,
                  c p • ((E (eR p.1)).conjTranspose * E (eR p.2))) =
                ∑ p : Fin 2 × Fin 2, c p •
                  CStarMatrix.ofMatrix.symm ((E (eR p.1)).conjTranspose * E (eR p.2)) := by
              ext i j
              simp only [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.sum_apply,
                CStarMatrix.smul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
            rw [hsymm_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Matrix.mul_smul, Matrix.smul_mul]
            congr 1
            exact congrArg Prod.fst (hpair p.1 p.2)
          · simp only [Prod.snd_sum, Prod.smul_snd, Prod.snd_zero]
            apply CStarMatrix.ofMatrix.symm.injective
            have hc2 := congrArg Prod.snd hc
            simp only [Prod.snd_sum, Prod.smul_snd, Prod.snd_zero, g] at hc2
            have hconj := congrArg (fun M : Matrix n n ℂ ↦ V * M * star V) hc2
            simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_zero, Matrix.zero_mul] at hconj
            refine Eq.trans ?_ hconj
            have hsymm_sum :
                CStarMatrix.ofMatrix.symm (∑ p : Fin 2 × Fin 2,
                  c p • (E (eR p.2) * (E (eR p.1)).conjTranspose)) =
                ∑ p : Fin 2 × Fin 2, c p •
                  CStarMatrix.ofMatrix.symm (E (eR p.2) * (E (eR p.1)).conjTranspose) := by
              ext i j
              simp only [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.sum_apply,
                CStarMatrix.smul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
            rw [hsymm_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Matrix.mul_smul, Matrix.smul_mul]
            congr 1
            exact congrArg Prod.snd (hpair p.1 p.2)
        have h0 := Fintype.linearIndependent_iff.mp hli_pairs c' hc'
        intro p
        have hq := h0 (eR p.1, eR p.2)
        simpa [c'] using hq
      let injMap : Wdiag →ₗ[ℂ] (n → ℂ) × ℂ :=
        { toFun := fun P ↦ (Matrix.diag P.1.1, P.1.2 a₀ a₀)
          map_add' := fun P Q ↦ rfl
          map_smul' := fun c P ↦ rfl }
      have hinj : Function.Injective injMap := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        rintro ⟨⟨P1, P2⟩, hP1, hP2, htr⟩ hmem
        change (Matrix.diag P1, P2 a₀ a₀) = (0, 0) at hmem
        have hmem1 : Matrix.diag P1 = 0 := (Prod.mk.inj hmem).1
        have hmem2 : P2 a₀ a₀ = 0 := (Prod.mk.inj hmem).2
        have hP1_zero : P1 = 0 := by
          ext a b
          by_cases hab : a = b
          · subst hab; exact congrFun hmem1 a
          · exact hP1 a b hab
        have htr2 : P2 a₀ a₀ + P2 a₁ a₁ = 0 := by
          have htr_sum : Matrix.trace P2 = P2 a₀ a₀ + P2 a₁ a₁ := by
            simp only [Matrix.trace, Matrix.diag_apply]
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀),
              ← Finset.add_sum_erase (Finset.univ.erase a₀) _
                (Finset.mem_erase.mpr ⟨Ne.symm ha01, Finset.mem_univ a₁⟩)]
            have hrest : ∑ a ∈ (Finset.univ.erase a₀).erase a₁, P2 a a = 0 := by
              refine Finset.sum_eq_zero fun a ha ↦ ?_
              rw [Finset.mem_erase, Finset.mem_erase] at ha
              rcases ha_cases a with rfl | rfl
              · exact absurd rfl ha.2.1
              · exact absurd rfl ha.1
            rw [hrest, add_zero]
          rw [← htr_sum, ← htr, hP1_zero, Matrix.trace_zero]
        have hP2_a1 : P2 a₁ a₁ = 0 := by linear_combination htr2 - hmem2
        have hP2_zero : P2 = 0 := by
          ext a b
          by_cases hab : a = b
          · subst hab
            rcases ha_cases a with rfl | rfl
            · exact hmem2
            · exact hP2_a1
          · exact hP2 a b hab
        exact Subtype.ext (Prod.ext hP1_zero hP2_zero)
      have hfinrank_Wdiag : Module.finrank ℂ Wdiag ≤ 3 := by
        have hle := LinearMap.finrank_le_finrank_of_injective hinj
        rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_self ℂ, hn] at hle
        omega
      have hspan_Wdiag : Submodule.span ℂ (Set.range g) ≤ Wdiag := by
        rw [Submodule.span_le]
        rintro _ ⟨p, rfl⟩
        exact hg_mem p
      have hfinrank_g : Module.finrank ℂ (Submodule.span ℂ (Set.range g)) = 4 := by
        rw [finrank_span_eq_card hg_li, Fintype.card_prod, Fintype.card_fin]
      have h4_le := Submodule.finrank_mono hspan_Wdiag
      omega
  have hr1 : r = 1 := by omega
  let i₀ : Fin r := ⟨0, by omega⟩
  let U : CStarMatrix n n ℂ := E i₀
  have hΦ_act : ∀ X : CStarMatrix n n ℂ, Φ X = U * X * U.conjTranspose := by
    intro X
    have hX := congrFun (congrArg DFunLike.coe hE_eq) X
    change Φ X = ∑ s : Fin r, E s * X * (E s).conjTranspose at hX
    rw [hX, Finset.sum_eq_single i₀]
    · intro s _ hs
      exfalso
      apply hs
      ext
      have hs1 : s.1 < 1 := hr1 ▸ s.2
      omega
    · intro h; exact absurd (Finset.mem_univ i₀) h
  refine ⟨U, ?_, hΦ_act⟩
  rw [Matrix.mem_unitaryGroup_iff]
  have hUU : U * U.conjTranspose = 1 := by
    have h1' := hΦ_act 1
    rw [h1, mul_one] at h1'
    exact h1'.symm
  ext i j
  exact congrFun (congrFun (congrArg CStarMatrix.ofMatrix.symm hUU) i) j

end Papers.arxiv_2305_05795
