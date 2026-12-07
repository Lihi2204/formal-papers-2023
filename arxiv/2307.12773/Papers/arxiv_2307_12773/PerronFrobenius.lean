module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Heson, Shannon Starr, Jacob Thornton,
   "Violation of Ferromagnetic Ordering of Energy Levels in Spin Rings for the Singlet",
   arXiv:2307.12773 (v5), https://arxiv.org/abs/2307.12773. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12773.Spectrum
public import Papers.arxiv_2307_12773.TemperleyLiebAction
public import Papers.arxiv_2307_12773.MomentumCommutators

/-!
# Perron–Frobenius Singlet Ground State, Symmetries, and Six-Site Witness

Formalizes Lemma 2.3 (`lem:first`, Section 2, lines 434–445) of Heson, Starr, and Thornton
(`arXiv:2307.12773v5`), establishing existence, strict positivity in the Hulthén bracket basis, and
non-degeneracy of the spin-singlet ground state $\Theta_L$ of $H^{\mathrm{FM}}(T_L)$ for every even
$L$, together with the open-chain Perron–Frobenius ground-state theorem in every highest-weight
sector, the exact $\mathcal{T}$, $\mathcal{R}$, $\mathcal{F}$, and $\mathcal{T}\mathcal{R}
\mathcal{F}$ quantum numbers of $\Theta_L$ (Section 2, lines 487–492), and the exact six-site
ground state verifying $E_{\min}^{\mathrm{FM}}(0; T_6) = \frac{5 - \sqrt{13}}{2} < \frac{6}{4}$ and
$\widehat{S}^+_1 \Theta_6 \neq 0$.

## Main declarations

* `Papers.arxiv_2307_12773.exists_unique_singlet_ground_state`: Perron–Frobenius existence,
  positivity, and non-degeneracy of the singlet ground state $\Theta_L$ for even $L$ (Lemma 2.3).
* `Papers.arxiv_2307_12773.singletGroundState`, `Papers.arxiv_2307_12773.singletGroundCoeffs`,
  `Papers.arxiv_2307_12773.singlet_ground_eigenspace_eq_span`: canonical unit-norm ground state
  $\Theta_L$, positive Hulthén coordinates, and one-dimensional ground eigenspace characterization.
* `Papers.arxiv_2307_12773.exists_openChain_perron_ground_state`: Perron–Frobenius ground-state
  uniqueness and strict Hulthén positivity for $H^{\mathrm{FM}}(C_L)$ in every highest-weight
  sector.
* `Papers.arxiv_2307_12773.translationOp_singletGroundState`,
  `Papers.arxiv_2307_12773.reflectionOp_singletGroundState`,
  `Papers.arxiv_2307_12773.spinFlipOp_singletGroundState`,
  `Papers.arxiv_2307_12773.shiftedReflectFlipOp_singletGroundState`: exact symmetry eigenvalues
  of $\Theta_L$.
* `Papers.arxiv_2307_12773.ringMinEnergy_six_zero`,
  `Papers.arxiv_2307_12773.ringMinEnergy_six_zero_lt_quarter`,
  `Papers.arxiv_2307_12773.widehatSpinPlus_one_singletGroundState_six_ne_zero`: exact six-site
  singlet ground energy and non-vacuity witness for Corollary `cor:SMA`.

## Source correspondence

* Section 2 (Lemma `lem:first`, lines 434–445): singlet ground-state existence, Hulthén positivity,
  and non-degeneracy.
* Section 2 (lines 487–492): $\mathcal{T}\Theta_L = -\Theta_L$,
  $\mathcal{R}\Theta_L = (-1)^{L/2}\Theta_L$, and $\mathcal{F}\Theta_L = \Theta_L$.

## Formalization Notes

None in this module.
-/

public section

open QuantumInformation
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2307_12773

/-! ### General Perron–Frobenius spectral bridge -/

section PerronBridge

private lemma spinSector_zero_eq_ker_casimirOp (L : ℕ) :
    spinSector L 0 = LinearMap.ker (casimirOp L) := by
  ext ψ; simp [mem_spinSector_zero_iff, LinearMap.mem_ker]

private lemma highestWeightSector_eq_inf (L k : ℕ) :
    highestWeightSector L k =
      LinearMap.ker (totalSpinPlus L) ⊓
        LinearMap.ker (totalSpinZ L - ((k : ℂ) / 2) • LinearMap.id) := by
  ext ψ; simp [mem_highestWeightSector_iff, LinearMap.mem_ker, sub_eq_zero]

private lemma mulVec_ofReal_eq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    A.map (algebraMap ℝ ℂ) *ᵥ (fun i ↦ (v i : ℂ)) = fun i ↦ ((A *ᵥ v) i : ℂ) := by
  ext i; simp [Matrix.mulVec, dotProduct]

private lemma shift_mulVec_complex_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (s E : ℝ) (z : ι → ℂ) :
    (s • (1 : Matrix ι ι ℝ) - M).map (algebraMap ℝ ℂ) *ᵥ z = ((s - E : ℝ) : ℂ) • z ↔
      M.map (algebraMap ℝ ℂ) *ᵥ z = (E : ℂ) • z := by
  have hsub : (s • (1 : Matrix ι ι ℝ) - M).map (algebraMap ℝ ℂ) *ᵥ z =
      (s : ℂ) • z - M.map (algebraMap ℝ ℂ) *ᵥ z := by
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.one_apply, sub_mul, Finset.sum_sub_distrib,
      apply_ite Complex.ofReal]
  rw [hsub, Complex.ofReal_sub, sub_smul]
  constructor <;> intro h
  · ext i
    have hi := congrFun h i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linear_combination -hi
  · rw [h]

private lemma exists_unique_perron_ground_state {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {H : QubitSpace L →ₗ[ℂ] QubitSpace L} {W : Submodule ℂ (QubitSpace L)}
    (hH : H.IsSymmetric) (hW : ∀ ψ ∈ W, H ψ ∈ W) (b : Module.Basis ι ℂ W)
    (M : Matrix ι ι ℝ) (s : ℝ)
    (hM : ∀ v : ι → ℂ, H (∑ i : ι, v i • (b i : QubitSpace L)) =
      ∑ j : ι, (M.map (algebraMap ℝ ℂ) *ᵥ v) j • (b j : QubitSpace L))
    (hirr : (s • (1 : Matrix ι ι ℝ) - M).IsIrreducible) :
    ∃ Θ : QubitSpace L, ∃ c : ι → ℝ,
      0 < s - minEnergy H W ∧ (∀ i : ι, 0 < c i) ∧
      (s • (1 : Matrix ι ι ℝ) - M) *ᵥ c = (s - minEnergy H W) • c ∧
      ‖Θ‖ = 1 ∧ Θ ∈ W ∧ Θ = ∑ i : ι, (c i : ℂ) • (b i : QubitSpace L) ∧
      H Θ = (minEnergy H W : ℂ) • Θ ∧
      ∀ ψ : QubitSpace L, ψ ∈ W →
        (H ψ = (minEnergy H W : ℂ) • ψ ↔ ψ ∈ Submodule.span ℂ {Θ}) := by
  set A : Matrix ι ι ℝ := s • (1 : Matrix ι ι ℝ) - M
  obtain ⟨r, hr_pos, v, hv_pos, hAv⟩ := hirr.exists_mulVec_eq_smul
  have hMv : M *ᵥ v = (s - r) • v := by
    have hsub : A *ᵥ v = s • v - M *ᵥ v := by simp [A, Matrix.sub_mulVec, Matrix.smul_mulVec]
    rw [hsub] at hAv
    ext i
    have hi := congrFun hAv i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  have hbasis_eq : ∀ ψ : QubitSpace L, (hψ : ψ ∈ W) →
      ψ = ∑ i : ι, b.repr ⟨ψ, hψ⟩ i • (b i : QubitSpace L) := fun ψ hψ ↦ by
    have hsum := congrArg Subtype.val (b.sum_repr ⟨ψ, hψ⟩)
    rw [Submodule.coe_sum] at hsum; simp only [SetLike.val_smul] at hsum; exact hsum.symm
  have hlinind : LinearIndependent ℂ (fun i : ι ↦ (b i : QubitSpace L)) :=
    b.linearIndependent.map' (Submodule.subtype W) (Submodule.ker_subtype W)
  have hcoord_eq : ∀ {u w : ι → ℂ},
      (∑ i : ι, u i • (b i : QubitSpace L)) = ∑ i : ι, w i • (b i : QubitSpace L) → u = w := by
    intro u w h
    have h0 : ∑ i : ι, (u i - w i) • (b i : QubitSpace L) = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, h, sub_self]
    funext i
    exact sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp hlinind) (fun j ↦ u j - w j) h0 i)
  have heig_mat : ∀ {ψ : QubitSpace L} (hψ : ψ ∈ W) {E : ℝ}, H ψ = (E : ℂ) • ψ →
      M.map (algebraMap ℝ ℂ) *ᵥ (fun i ↦ b.repr ⟨ψ, hψ⟩ i) =
        (E : ℂ) • (fun i ↦ b.repr ⟨ψ, hψ⟩ i) := by
    intro ψ hψ E heig
    set z : ι → ℂ := fun i ↦ b.repr ⟨ψ, hψ⟩ i
    have h1 := heig
    rw [hbasis_eq ψ hψ] at h1
    change H (∑ i : ι, z i • (b i : QubitSpace L)) =
      (E : ℂ) • ∑ i : ι, z i • (b i : QubitSpace L) at h1
    rw [hM, Finset.smul_sum] at h1
    exact hcoord_eq (by simpa only [Pi.smul_apply, smul_eq_mul, smul_smul] using h1)
  let φ : QubitSpace L := ∑ i : ι, (v i : ℂ) • (b i : QubitSpace L)
  have hφW : φ ∈ W := Submodule.sum_mem W fun i _ ↦ Submodule.smul_mem W _ (b i).2
  have hφ_ne : φ ≠ 0 := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    intro h0
    have h0' : (∑ i : ι, (v i : ℂ) • (b i : QubitSpace L)) =
        ∑ i : ι, (0 : ℂ) • (b i : QubitSpace L) := by simpa [φ] using h0
    exact (hv_pos i₀).ne' (Complex.ofReal_eq_zero.mp (congrFun (hcoord_eq h0') i₀))
  have hHφ : H φ = ((s - r : ℝ) : ℂ) • φ := by
    dsimp only [φ]
    rw [hM, mulVec_ofReal_eq, hMv, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only; rw [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, smul_smul]
  have hE_le : minEnergy H W ≤ s - r := minEnergy_le_of_eigenvector hH hW hφW hφ_ne hHφ
  have hW_ne : W ≠ ⊥ := fun hbot ↦ hφ_ne (by simpa [hbot] using hφW)
  obtain ⟨ψ₀, hψ₀W, hψ₀_norm, hψ₀_eig⟩ := exists_minEnergy_eigenvector hH hW hW_ne
  have hψ₀_ne : ψ₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hψ₀_norm; norm_num at hψ₀_norm
  set z₀ : ι → ℂ := fun i ↦ b.repr ⟨ψ₀, hψ₀W⟩ i
  have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ hψ₀_ne <| by
    rw [hbasis_eq ψ₀ hψ₀W]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [show b.repr ⟨ψ₀, hψ₀W⟩ i = 0 from congrFun h0 i, zero_smul]
  have hAz₀ : A.map (↑) *ᵥ z₀ = ((s - minEnergy H W : ℝ) : ℂ) • z₀ := by
    rw [show A.map (↑) = A.map (algebraMap ℝ ℂ) by ext i j; simp]
    exact (shift_mulVec_complex_iff M s (minEnergy H W) z₀).mpr (heig_mat hψ₀W hψ₀_eig)
  have hnorm_le : ‖((s - minEnergy H W : ℝ) : ℂ)‖ ≤ r :=
    Matrix.norm_le_of_mulVec_le_smul hirr.nonneg hv_pos hAv.le hz₀_ne hAz₀
  rw [Complex.norm_real, Real.norm_eq_abs] at hnorm_le
  have hr_eq : r = s - minEnergy H W := by linarith [(le_abs_self _).trans hnorm_le]
  subst hr_eq
  have hnorm_pos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ_ne
  let c : ι → ℝ := fun i ↦ ‖φ‖⁻¹ * v i
  let Θ : QubitSpace L := ((‖φ‖⁻¹ : ℝ) : ℂ) • φ
  have hc_pos : ∀ i : ι, 0 < c i := fun i ↦ mul_pos (inv_pos.mpr hnorm_pos) (hv_pos i)
  have hAc : A *ᵥ c = (s - minEnergy H W) • c := by
    change A *ᵥ (‖φ‖⁻¹ • v) = (s - minEnergy H W) • (‖φ‖⁻¹ • v)
    rw [Matrix.mulVec_smul, hAv, smul_comm]
  have hΘ_norm : ‖Θ‖ = 1 := by
    dsimp only [Θ]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
      inv_mul_cancel₀ hnorm_pos.ne']
  have hΘ_sum : Θ = ∑ i : ι, (c i : ℂ) • (b i : QubitSpace L) := by
    dsimp only [Θ, φ, c]; rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, Complex.ofReal_mul]
  have hHΘ : H Θ = (minEnergy H W : ℂ) • Θ := by
    dsimp only [Θ]
    rw [map_smul, hHφ, smul_comm, show s - (s - minEnergy H W) = minEnergy H W by ring]
  refine ⟨Θ, c, hr_pos, hc_pos, hAc, hΘ_norm, Submodule.smul_mem W _ hφW, hΘ_sum, hHΘ,
    fun ψ hψW ↦ ⟨fun heig ↦ ?_, fun hspan ↦ ?_⟩⟩
  · set z : ι → ℂ := fun i ↦ b.repr ⟨ψ, hψW⟩ i
    have hAz : A.map (algebraMap ℝ ℂ) *ᵥ z = ((s - minEnergy H W : ℝ) : ℂ) • z :=
      (shift_mulVec_complex_iff M s (minEnergy H W) z).mpr (heig_mat hψW heig)
    have hAre : A *ᵥ (fun i ↦ (z i).re) = (s - minEnergy H W) • (fun i ↦ (z i).re) := by
      ext i
      have hi := congrArg Complex.re (congrFun hAz i)
      simpa [Matrix.mulVec, dotProduct, Complex.re_sum] using hi
    have hAim : A *ᵥ (fun i ↦ (z i).im) = (s - minEnergy H W) • (fun i ↦ (z i).im) := by
      ext i
      have hi := congrArg Complex.im (congrFun hAz i)
      simpa [Matrix.mulVec, dotProduct, Complex.im_sum] using hi
    obtain ⟨a, ha⟩ := hirr.exists_eq_smul_of_mulVec_eq_smul hc_pos hAc hAre
    obtain ⟨d, hd⟩ := hirr.exists_eq_smul_of_mulVec_eq_smul hc_pos hAc hAim
    let μ : ℂ := ⟨a, d⟩
    have hψ_eq : ψ = μ • Θ := by
      rw [hbasis_eq ψ hψW, hΘ_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul]; congr 1
      exact Complex.ext (by simpa [μ, z] using congrFun ha i)
        (by simpa [μ, z] using congrFun hd i)
    rw [hψ_eq]
    exact Submodule.smul_mem _ μ (Submodule.mem_span_singleton_self Θ)
  · obtain ⟨μ, rfl⟩ := Submodule.mem_span_singleton.mp hspan
    rw [map_smul, hHΘ, smul_comm]

end PerronBridge

/-! ### Lemma 2.3 (`lem:first`): singlet ground state uniqueness and positivity -/

section SingletGroundState

private lemma exists_unique_singlet_ground_state_zero :
    ∃ Θ : QubitSpace 0, ∃ c : TauCeti.PlanarMatching 0 → ℝ,
      ‖Θ‖ = 1 ∧ Θ ∈ spinSector 0 0 ∧ (∀ M : TauCeti.PlanarMatching 0, 0 < c M) ∧
      Θ = ∑ M : TauCeti.PlanarMatching 0, (c M : ℂ) • hulthenSingletVec M ∧
      ringHamiltonian 0 Θ = (ringMinEnergy 0 0 : ℂ) • Θ ∧
      ∀ ψ : QubitSpace 0, ψ ∈ spinSector 0 0 →
        (ringHamiltonian 0 ψ = (ringMinEnergy 0 0 : ℂ) • ψ ↔ ψ ∈ Submodule.span ℂ {Θ}) := by
  have hH0 : ringHamiltonian 0 = 0 := by
    rw [ringHamiltonian_def, Finset.univ_eq_empty, Finset.sum_empty]
  have hallUp0 : allUpKet 0 ∈ spinSector 0 0 := by
    rw [allUpKet_def]; exact allUp_mem_spinSector (by decide : Even 0)
  have hE0 : ringMinEnergy 0 0 = 0 := by
    rw [ringMinEnergy_def]
    refine eq_minEnergy_of_le_rayleighQuotient (allUp_mem_spinSector (by decide : Even 0))
      (ket_ne_zero _) ?_ fun ψ _ _ ↦ ?_ <;>
      rw [rayleighQuotient_def, hH0, LinearMap.zero_apply, inner_zero_right, Complex.zero_re,
        zero_div]
  let M₀ : TauCeti.PlanarMatching 0 := TauCeti.PlanarMatching.nested 0
  have hvec : hulthenSingletVec M₀ = allUpKet 0 := by
    rw [hulthenSingletVec_def, hulthenHalfVec_def,
      Finset.eq_empty_of_isEmpty (leftEndpoints _), singletProdOp_empty, LinearMap.id_apply]
  refine ⟨allUpKet 0, fun _ ↦ 1, by rw [allUpKet_def, norm_ket], hallUp0, fun _ ↦ zero_lt_one, ?_,
    by rw [hH0, hE0, LinearMap.zero_apply, Complex.ofReal_zero, zero_smul], fun ψ _ ↦ ?_⟩
  · rw [Finset.sum_eq_single M₀ (fun M _ hne ↦ absurd (TauCeti.PlanarMatching.ext fun a ↦
        Fin.elim0 a) hne) (fun h ↦ absurd (Finset.mem_univ M₀) h),
      Complex.ofReal_one, one_smul, hvec]
  · rw [hH0, hE0, LinearMap.zero_apply, Complex.ofReal_zero, zero_smul]
    refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
    have hψ : ψ = ψ.ofLp (fun _ ↦ false) • allUpKet 0 := by
      ext x; simp [show x = fun _ ↦ false from funext fun a ↦ Fin.elim0 a]
    rw [hψ]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- **Lemma 2.3** (`lem:first`, Section 2, lines 434–445): for every even $L$, the ferromagnetic
Heisenberg spin-ring Hamiltonian $H^{\mathrm{FM}}(T_L)$ restricted to the spin-singlet subspace
$\mathcal{H}_{\mathrm{tot}}(0)$ admits a unit-norm ground state $\Theta_L$ with strictly positive
coefficients in the Hulthén bracket basis, and the ground-state eigenspace in
$\mathcal{H}_{\mathrm{tot}}(0)$ is one-dimensional and spanned by $\Theta_L$. -/
theorem exists_unique_singlet_ground_state {L : ℕ} (hL : Even L) :
    ∃ Θ : QubitSpace L, ∃ c : TauCeti.PlanarMatching L → ℝ,
      ‖Θ‖ = 1 ∧
      Θ ∈ spinSector L 0 ∧
      (∀ M : TauCeti.PlanarMatching L, 0 < c M) ∧
      Θ = ∑ M : TauCeti.PlanarMatching L, (c M : ℂ) • hulthenSingletVec M ∧
      ringHamiltonian L Θ = (ringMinEnergy L 0 : ℂ) • Θ ∧
      ∀ ψ : QubitSpace L, ψ ∈ spinSector L 0 →
        (ringHamiltonian L ψ = (ringMinEnergy L 0 : ℂ) • ψ ↔ ψ ∈ Submodule.span ℂ {Θ}) := by
  by_cases hL0 : L = 0
  · subst hL0; exact exists_unique_singlet_ground_state_zero
  · have hL2 : 2 ≤ L := by obtain ⟨m, rfl⟩ := hL; omega
    have : Nonempty (TauCeti.PlanarMatching L) :=
      ⟨TauCeti.HalfDiagram.zeroEquivPlanarMatching L
        (canonicalHalfDiagram (Nat.zero_le L) (by simpa using hL))⟩
    have hW : ∀ ψ ∈ LinearMap.ker (casimirOp L),
        ringHamiltonian L ψ ∈ LinearMap.ker (casimirOp L) := by
      simpa [spinSector_zero_eq_ker_casimirOp] using mapsTo_spinSector_ringHamiltonian L 0
    obtain ⟨Θ, c, -, hc_pos, -, hnorm, hΘW, hΘ_sum, hHΘ, huniq⟩ :=
      exists_unique_perron_ground_state (isSymmetric_ringHamiltonian L) hW (hulthenSingletBasis hL)
        (ringSingletMatrix hL2) ((L + 1 : ℝ))
        (fun v ↦ by
          simpa [hulthenSingletBasis_apply] using ringHamiltonian_sum_hulthenSingletVec hL hL2 v)
        (by simpa [ringSingletShiftMatrix_def] using ringSingletShiftMatrix_isIrreducible hL hL2)
    have hE : minEnergy (ringHamiltonian L) (LinearMap.ker (casimirOp L)) = ringMinEnergy L 0 := by
      rw [ringMinEnergy_def, spinSector_zero_eq_ker_casimirOp]
    rw [hE] at hHΘ huniq
    exact ⟨Θ, c, hnorm, by rwa [spinSector_zero_eq_ker_casimirOp], hc_pos,
      by simpa [hulthenSingletBasis_apply] using hΘ_sum, hHΘ,
      fun ψ hψ ↦ huniq ψ (by rwa [← spinSector_zero_eq_ker_casimirOp])⟩

/-- Canonical unit-norm Perron–Frobenius singlet ground state $\Theta_L$ of $H^{\mathrm{FM}}(T_L)$
for even $L$ (Lemma 2.3). -/
noncomputable def singletGroundState {L : ℕ} (hL : Even L) : QubitSpace L :=
  (exists_unique_singlet_ground_state hL).choose

/-- Strictly positive Hulthén-basis expansion coefficients of `singletGroundState hL`. -/
noncomputable def singletGroundCoeffs {L : ℕ} (hL : Even L) : TauCeti.PlanarMatching L → ℝ :=
  (exists_unique_singlet_ground_state hL).choose_spec.choose

/-- `singletGroundState hL` has unit norm: $\|\Theta_L\| = 1$. -/
lemma singletGroundState_norm {L : ℕ} (hL : Even L) : ‖singletGroundState hL‖ = 1 :=
  (exists_unique_singlet_ground_state hL).choose_spec.choose_spec.1

/-- `singletGroundState hL` is nonzero. -/
lemma singletGroundState_ne_zero {L : ℕ} (hL : Even L) : singletGroundState hL ≠ 0 := fun h0 ↦ by
  have h := singletGroundState_norm hL; rw [h0, norm_zero] at h; norm_num at h

/-- `singletGroundState hL` lies in the spin-singlet subspace $\mathcal{H}_{\mathrm{tot}}(0)$. -/
lemma singletGroundState_mem_spinSector {L : ℕ} (hL : Even L) :
    singletGroundState hL ∈ spinSector L 0 :=
  (exists_unique_singlet_ground_state hL).choose_spec.choose_spec.2.1

/-- Every Hulthén-basis coefficient of `singletGroundState hL` is strictly positive. -/
lemma singletGroundCoeffs_pos {L : ℕ} (hL : Even L) (M : TauCeti.PlanarMatching L) :
    0 < singletGroundCoeffs hL M :=
  (exists_unique_singlet_ground_state hL).choose_spec.choose_spec.2.2.1 M

/-- Hulthén bracket basis expansion of `singletGroundState hL`. -/
lemma singletGroundState_eq_sum {L : ℕ} (hL : Even L) :
    singletGroundState hL =
      ∑ M : TauCeti.PlanarMatching L, (singletGroundCoeffs hL M : ℂ) • hulthenSingletVec M :=
  (exists_unique_singlet_ground_state hL).choose_spec.choose_spec.2.2.2.1

/-- Eigenvalue equation $H^{\mathrm{FM}}(T_L)\Theta_L = E_{\min}^{\mathrm{FM}}(0; T_L)\Theta_L$. -/
lemma ringHamiltonian_singletGroundState {L : ℕ} (hL : Even L) :
    ringHamiltonian L (singletGroundState hL) =
      (ringMinEnergy L 0 : ℂ) • singletGroundState hL :=
  (exists_unique_singlet_ground_state hL).choose_spec.choose_spec.2.2.2.2.1

/-- Non-degeneracy of the singlet ground state (Lemma 2.3, Section 2, lines 442–443):
$\{\psi \in \mathcal{H}_{\mathrm{tot}}(0) : H^{\mathrm{FM}}(T_L)\psi =
E_{\min}^{\mathrm{FM}}(0; T_L)\psi\} = \mathrm{span}_{\mathbb{C}}\{\Theta_L\}$. -/
theorem singlet_ground_eigenspace_eq_span {L : ℕ} (hL : Even L) :
    {ψ : QubitSpace L | ψ ∈ spinSector L 0 ∧
        ringHamiltonian L ψ = (ringMinEnergy L 0 : ℂ) • ψ} =
      (Submodule.span ℂ {singletGroundState hL} : Set (QubitSpace L)) := by
  have huniq := (exists_unique_singlet_ground_state hL).choose_spec.choose_spec.2.2.2.2.2
  ext ψ
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
  refine ⟨fun ⟨hψ, heig⟩ ↦ (huniq ψ hψ).mp heig, fun hspan ↦ ?_⟩
  obtain ⟨μ, rfl⟩ := Submodule.mem_span_singleton.mp hspan
  exact ⟨Submodule.smul_mem _ μ (singletGroundState_mem_spinSector hL),
    by rw [map_smul, ringHamiltonian_singletGroundState hL, smul_comm]⟩

private lemma ringSingletShiftMatrix_mulVec_of_eigenvector {L : ℕ} (hL : Even L) (hL2 : 2 ≤ L)
    {w : TauCeti.PlanarMatching L → ℝ} {E : ℝ}
    (heig : ringHamiltonian L (∑ M : TauCeti.PlanarMatching L, (w M : ℂ) • hulthenSingletVec M) =
      (E : ℂ) • ∑ M : TauCeti.PlanarMatching L, (w M : ℂ) • hulthenSingletVec M) :
    ringSingletShiftMatrix hL2 *ᵥ w = ((L + 1 : ℝ) - E) • w := by
  rw [ringHamiltonian_sum_hulthenSingletVec hL hL2, Finset.smul_sum] at heig
  have hlin := Fintype.linearIndependent_iff.mp (linearIndependent_hulthenSingletVec L)
  have hdiff : ∑ M : TauCeti.PlanarMatching L,
      (((ringSingletMatrix hL2).map (algebraMap ℝ ℂ) *ᵥ fun N ↦ (w N : ℂ)) M -
        (E : ℂ) * (w M : ℂ)) • hulthenSingletVec M = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, ← smul_smul, heig, sub_self]
  have hMw : ringSingletMatrix hL2 *ᵥ w = E • w := by
    ext M
    have hM := sub_eq_zero.mp (hlin _ hdiff M)
    rw [mulVec_ofReal_eq] at hM
    exact Complex.ofReal_inj.mp (by simpa using hM)
  rw [ringSingletShiftMatrix_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hMw,
    sub_smul]

/-- The Hulthén coefficient vector `singletGroundCoeffs hL` is a Perron–Frobenius eigenvector of
`ringSingletShiftMatrix hL2` with eigenvalue $(L + 1) - E_{\min}^{\mathrm{FM}}(0; T_L)$. -/
theorem ringSingletShiftMatrix_mulVec_singletGroundCoeffs {L : ℕ} (hL : Even L) (hL2 : 2 ≤ L) :
    ringSingletShiftMatrix hL2 *ᵥ singletGroundCoeffs hL =
      ((L + 1 : ℝ) - ringMinEnergy L 0) • singletGroundCoeffs hL := by
  have heig := ringHamiltonian_singletGroundState hL
  rw [singletGroundState_eq_sum hL] at heig
  exact ringSingletShiftMatrix_mulVec_of_eigenvector hL hL2 heig

/-- Perron–Frobenius recognition criterion: for even $L \ge 2$, any strictly positive Hulthén
combination that is an eigenvector of $H^{\mathrm{FM}}(T_L)$ with real eigenvalue $E$ forces
$E_{\min}^{\mathrm{FM}}(0; T_L) = E$ and must be a positive real multiple of
`singletGroundState hL`. -/
theorem ringMinEnergy_eq_of_positive_hulthen_eigenvector {L : ℕ} (hL : Even L) (hL2 : 2 ≤ L)
    {w : TauCeti.PlanarMatching L → ℝ} {E : ℝ} (hw : ∀ M : TauCeti.PlanarMatching L, 0 < w M)
    (heig : ringHamiltonian L (∑ M : TauCeti.PlanarMatching L, (w M : ℂ) • hulthenSingletVec M) =
      (E : ℂ) • ∑ M : TauCeti.PlanarMatching L, (w M : ℂ) • hulthenSingletVec M) :
    ringMinEnergy L 0 = E ∧
      ∃ c : ℝ, 0 < c ∧
        (∑ M : TauCeti.PlanarMatching L, (w M : ℂ) • hulthenSingletVec M) =
          (c : ℂ) • singletGroundState hL := by
  have : Nonempty (TauCeti.PlanarMatching L) :=
    ⟨TauCeti.HalfDiagram.zeroEquivPlanarMatching L
      (canonicalHalfDiagram (Nat.zero_le L) (by simpa using hL))⟩
  have hSw := ringSingletShiftMatrix_mulVec_of_eigenvector hL hL2 heig
  have hirr := ringSingletShiftMatrix_isIrreducible hL hL2
  have hw0 : w ≠ 0 := by
    obtain ⟨M₀⟩ := ‹Nonempty (TauCeti.PlanarMatching L)›
    exact fun h0 ↦ (hw M₀).ne' (congrFun h0 M₀)
  have hSgs := ringSingletShiftMatrix_mulVec_singletGroundCoeffs hL hL2
  have hEq := hirr.eq_of_mulVec_eq_smul_of_nonneg (singletGroundCoeffs_pos hL) hSgs
    (fun M ↦ (hw M).le) hw0 hSw
  obtain ⟨c, hc_pos, hwc⟩ := hirr.exists_pos_eq_smul_of_mulVec_eq_smul (singletGroundCoeffs_pos hL)
    hSgs (fun M ↦ (hw M).le) hw0 hSw
  refine ⟨by linarith, c, hc_pos, ?_⟩
  rw [singletGroundState_eq_sum hL, Finset.smul_sum]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  have hM := congrFun hwc M
  simp only [Pi.smul_apply, smul_eq_mul] at hM
  rw [hM, Complex.ofReal_mul, smul_smul]

end SingletGroundState

/-! ### Open-chain Perron–Frobenius ground state in every highest-weight sector -/

section OpenChainPerron

/-- Perron–Frobenius ground-state theorem for the open-chain ferromagnetic Heisenberg Hamiltonian
$H^{\mathrm{FM}}(C_L)$ in every highest-weight sector `highestWeightSector L k` ($k \le L$,
$L + k$ even): `openChainShiftMatrix L k` has positive Perron root
$(L + 1) - E_{\min}(H^{\mathrm{FM}}(C_L); \mathcal{H}_{\mathrm{hw}}(k))$ with a strictly positive
Hulthén eigenvector whose linear combination is a unit-norm ground state spanning the entire
minimal-energy eigenspace in `highestWeightSector L k`. -/
theorem exists_openChain_perron_ground_state {L k : ℕ} (hk : k ≤ L) (he : Even (L + k)) :
    ∃ Θ : QubitSpace L, ∃ v : TauCeti.HalfDiagram L k → ℝ,
      0 < (L + 1 : ℝ) - minEnergy (openChainHamiltonian L) (highestWeightSector L k) ∧
      (∀ D : TauCeti.HalfDiagram L k, 0 < v D) ∧
      openChainShiftMatrix L k *ᵥ v =
        ((L + 1 : ℝ) - minEnergy (openChainHamiltonian L) (highestWeightSector L k)) • v ∧
      ‖Θ‖ = 1 ∧
      Θ ∈ highestWeightSector L k ∧
      Θ = ∑ D : TauCeti.HalfDiagram L k, (v D : ℂ) • hulthenHalfVec D ∧
      openChainHamiltonian L Θ =
        (minEnergy (openChainHamiltonian L) (highestWeightSector L k) : ℂ) • Θ ∧
      ∀ ψ : QubitSpace L, ψ ∈ highestWeightSector L k →
        (openChainHamiltonian L ψ =
          (minEnergy (openChainHamiltonian L) (highestWeightSector L k) : ℂ) • ψ ↔
          ψ ∈ Submodule.span ℂ {Θ}) := by
  have : Nonempty (TauCeti.HalfDiagram L k) := ⟨canonicalHalfDiagram hk he⟩
  have hWeq := highestWeightSector_eq_inf L k
  have hW : ∀ ψ ∈ LinearMap.ker (totalSpinPlus L) ⊓
      LinearMap.ker (totalSpinZ L - ((k : ℂ) / 2) • LinearMap.id),
      openChainHamiltonian L ψ ∈ LinearMap.ker (totalSpinPlus L) ⊓
        LinearMap.ker (totalSpinZ L - ((k : ℂ) / 2) • LinearMap.id) := by
    simpa [hWeq] using mapsTo_highestWeightSector_openChainHamiltonian L k
  obtain ⟨Θ, v, hr_pos, hv_pos, hAv, hnorm, hΘW, hΘ_sum, hHΘ, huniq⟩ :=
    exists_unique_perron_ground_state (isSymmetric_openChainHamiltonian L) hW
      (hulthenHalfBasis hk he) (openChainHulthenMatrix L k) ((L + 1 : ℝ))
      (fun w ↦ by
        simp_rw [hulthenHalfBasis_apply]; exact openChainHamiltonian_sum_hulthenHalfVec w)
      (by simpa [openChainShiftMatrix_def] using openChainShiftMatrix_isIrreducible hk he)
  simp_rw [hulthenHalfBasis_apply] at hΘ_sum
  rw [hWeq]
  exact ⟨Θ, v, hr_pos, hv_pos, by simpa [openChainShiftMatrix_def] using hAv, hnorm, hΘW, hΘ_sum,
    hHΘ, huniq⟩

end OpenChainPerron

/-! ### Symmetry quantum numbers of the singlet ground state $\Theta_L$ -/

section SymmetryQuantumNumbers

private lemma symmetry_singletGroundState_of_hulthen_perm {L : ℕ} (hL : Even L)
    (U : QubitSpace L →ₗ[ℂ] QubitSpace L) (ε : ℂ) (σ : Equiv.Perm (TauCeti.PlanarMatching L))
    (hcomm : U ∘ₗ ringHamiltonian L = ringHamiltonian L ∘ₗ U)
    (hU : ∀ M : TauCeti.PlanarMatching L, U (hulthenSingletVec M) = ε • hulthenSingletVec (σ M)) :
    U (singletGroundState hL) = ε • singletGroundState hL := by
  have : Nonempty (TauCeti.PlanarMatching L) :=
    ⟨TauCeti.HalfDiagram.zeroEquivPlanarMatching L
      (canonicalHalfDiagram (Nat.zero_le L) (by simpa using hL))⟩
  have hU_sum : U (singletGroundState hL) =
      ∑ M : TauCeti.PlanarMatching L,
        (ε * (singletGroundCoeffs hL (σ.symm M) : ℂ)) • hulthenSingletVec M := by
    rw [singletGroundState_eq_sum hL, map_sum]
    simp_rw [map_smul, hU, smul_smul, mul_comm _ ε]
    rw [← Equiv.sum_comp σ.symm]
    exact Finset.sum_congr rfl fun M _ ↦ by simp
  have hU_mem : U (singletGroundState hL) ∈ spinSector L 0 := by
    rw [hU_sum]
    exact Submodule.sum_mem _ fun M _ ↦ Submodule.smul_mem _ _
      (mem_spinSector_zero_iff.mpr (casimirOp_hulthenSingletVec M))
  have hU_eig : ringHamiltonian L (U (singletGroundState hL)) =
      (ringMinEnergy L 0 : ℂ) • U (singletGroundState hL) := by
    have h1 := LinearMap.congr_fun hcomm (singletGroundState hL)
    simp only [LinearMap.comp_apply] at h1
    rw [← h1, ringHamiltonian_singletGroundState hL, map_smul]
  have hspan : U (singletGroundState hL) ∈ Submodule.span ℂ {singletGroundState hL} := by
    have hmem : U (singletGroundState hL) ∈
        {ψ : QubitSpace L | ψ ∈ spinSector L 0 ∧
          ringHamiltonian L ψ = (ringMinEnergy L 0 : ℂ) • ψ} := ⟨hU_mem, hU_eig⟩
    rwa [singlet_ground_eigenspace_eq_span hL] at hmem
  obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp hspan
  have hcoord : ∀ M : TauCeti.PlanarMatching L,
      ε * (singletGroundCoeffs hL (σ.symm M) : ℂ) = μ * (singletGroundCoeffs hL M : ℂ) := by
    have hEq : ∑ M : TauCeti.PlanarMatching L,
          (ε * (singletGroundCoeffs hL (σ.symm M) : ℂ)) • hulthenSingletVec M =
        ∑ M : TauCeti.PlanarMatching L,
          (μ * (singletGroundCoeffs hL M : ℂ)) • hulthenSingletVec M := by
      calc ∑ M : TauCeti.PlanarMatching L,
            (ε * (singletGroundCoeffs hL (σ.symm M) : ℂ)) • hulthenSingletVec M
          = U (singletGroundState hL) := hU_sum.symm
        _ = μ • singletGroundState hL := hμ.symm
        _ = ∑ M : TauCeti.PlanarMatching L,
            (μ * (singletGroundCoeffs hL M : ℂ)) • hulthenSingletVec M := by
            rw [singletGroundState_eq_sum hL, Finset.smul_sum]
            exact Finset.sum_congr rfl fun M _ ↦ by rw [smul_smul]
    have hdiff : ∑ M : TauCeti.PlanarMatching L,
        (ε * (singletGroundCoeffs hL (σ.symm M) : ℂ) - μ * (singletGroundCoeffs hL M : ℂ)) •
          hulthenSingletVec M = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, hEq, sub_self]
    intro M
    exact sub_eq_zero.mp
      (Fintype.linearIndependent_iff.mp (linearIndependent_hulthenSingletVec L) _ hdiff M)
  have hsum_pos : (0 : ℝ) < ∑ M : TauCeti.PlanarMatching L, singletGroundCoeffs hL M :=
    Finset.sum_pos (fun M _ ↦ singletGroundCoeffs_pos hL M) Finset.univ_nonempty
  have hsum_ne : (∑ M : TauCeti.PlanarMatching L, (singletGroundCoeffs hL M : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_sum]; exact Complex.ofReal_ne_zero.mpr hsum_pos.ne'
  have hsum_eq :
      ε * ∑ M : TauCeti.PlanarMatching L, (singletGroundCoeffs hL M : ℂ) =
        μ * ∑ M : TauCeti.PlanarMatching L, (singletGroundCoeffs hL M : ℂ) := by
    calc ε * ∑ M : TauCeti.PlanarMatching L, (singletGroundCoeffs hL M : ℂ)
        = ε * ∑ M : TauCeti.PlanarMatching L, (singletGroundCoeffs hL (σ.symm M) : ℂ) := by
          rw [← Equiv.sum_comp σ.symm (fun M ↦ (singletGroundCoeffs hL M : ℂ))]
      _ = ∑ M : TauCeti.PlanarMatching L, ε * (singletGroundCoeffs hL (σ.symm M) : ℂ) :=
          Finset.mul_sum ..
      _ = ∑ M : TauCeti.PlanarMatching L, μ * (singletGroundCoeffs hL M : ℂ) :=
          Finset.sum_congr rfl fun M _ ↦ hcoord M
      _ = μ * ∑ M : TauCeti.PlanarMatching L, (singletGroundCoeffs hL M : ℂ) :=
          (Finset.mul_sum ..).symm
  rw [← hμ, mul_right_cancel₀ hsum_ne hsum_eq]

/-- Lattice translation quantum number of the singlet ground state $\Theta_L$ for even $L \ge 2$:
$\mathcal{T}\Theta_L = -\Theta_L$ (Section 2, lines 487–492). -/
theorem translationOp_singletGroundState {L : ℕ} (hL : Even L) (hL2 : 2 ≤ L) :
    translationOp L (singletGroundState hL) = -singletGroundState hL := by
  simpa using symmetry_singletGroundState_of_hulthen_perm hL (translationOp L) (-1 : ℂ)
    (TauCeti.PlanarMatching.rotate L).symm (translationOp_comp_ringHamiltonian L)
    (translationOp_hulthenSingletVec hL hL2)

/-- Lattice reflection quantum number of the singlet ground state $\Theta_L$ for even $L$:
$\mathcal{R}\Theta_L = (-1)^{L/2}\Theta_L$ (Section 2, lines 487–492). -/
theorem reflectionOp_singletGroundState {L : ℕ} (hL : Even L) :
    reflectionOp L (singletGroundState hL) = (-1 : ℂ) ^ (L / 2) • singletGroundState hL :=
  symmetry_singletGroundState_of_hulthen_perm hL (reflectionOp L) ((-1 : ℂ) ^ (L / 2))
    (TauCeti.PlanarMatching.reflect L) (reflectionOp_comp_ringHamiltonian L)
    (reflectionOp_hulthenSingletVec hL)

/-- Global spin-flip quantum number of the singlet ground state $\Theta_L$ for even $L$:
$\mathcal{F}\Theta_L = \Theta_L$. -/
theorem spinFlipOp_singletGroundState {L : ℕ} (hL : Even L) :
    spinFlipOp L (singletGroundState hL) = singletGroundState hL := by
  rw [singletGroundState_eq_sum hL, map_sum]
  exact Finset.sum_congr rfl fun M _ ↦ by rw [map_smul, spinFlipOp_hulthenSingletVec hL M]

/-- Shifted reflection-flip quantum number of the singlet ground state $\Theta_L$ for even
$L \ge 2$: $\mathcal{T}\mathcal{R}\mathcal{F}\Theta_L = -(-1)^{L/2}\Theta_L$. -/
theorem shiftedReflectFlipOp_singletGroundState {L : ℕ} (hL : Even L) (hL2 : 2 ≤ L) :
    shiftedReflectFlipOp L (singletGroundState hL) =
      -((-1 : ℂ) ^ (L / 2) • singletGroundState hL) := by
  rw [shiftedReflectFlipOp_def, LinearMap.comp_apply, LinearMap.comp_apply,
    spinFlipOp_singletGroundState hL, reflectionOp_singletGroundState hL, map_smul,
    translationOp_singletGroundState hL hL2, smul_neg]

end SymmetryQuantumNumbers

/-! ### Exact $L = 6$ singlet ground state and non-vacuity witness for Corollary `cor:SMA` -/

section SixSiteSingletWitness

private def mkPlanarSix (p : Fin 6 → Fin 6) (hinv : Function.Involutive p)
    (hne : ∀ a, p a ≠ a)
    (hnc : (hinv.toPerm p).IsNoncrossingMatching) : TauCeti.PlanarMatching 6 :=
  ⟨⟨hinv.toPerm p, TauCeti.isPerfectMatching_iff.mpr ⟨hinv, hne⟩⟩, hnc⟩

private def sixAlt0Fun : Fin 6 → Fin 6 := ![1, 0, 3, 2, 5, 4]
private def sixAlt1Fun : Fin 6 → Fin 6 := ![5, 2, 1, 4, 3, 0]
private def sixLong0Fun : Fin 6 → Fin 6 := ![5, 4, 3, 2, 1, 0]
private def sixLong1Fun : Fin 6 → Fin 6 := ![1, 0, 5, 4, 3, 2]
private def sixLong2Fun : Fin 6 → Fin 6 := ![3, 2, 1, 0, 5, 4]

private def sixAlt0 : TauCeti.PlanarMatching 6 :=
  mkPlanarSix sixAlt0Fun (fun a ↦ by fin_cases a <;> decide) (by decide) (by decide)
private def sixAlt1 : TauCeti.PlanarMatching 6 :=
  mkPlanarSix sixAlt1Fun (fun a ↦ by fin_cases a <;> decide) (by decide) (by decide)
private def sixLong0 : TauCeti.PlanarMatching 6 :=
  mkPlanarSix sixLong0Fun (fun a ↦ by fin_cases a <;> decide) (by decide) (by decide)
private def sixLong1 : TauCeti.PlanarMatching 6 :=
  mkPlanarSix sixLong1Fun (fun a ↦ by fin_cases a <;> decide) (by decide) (by decide)
private def sixLong2 : TauCeti.PlanarMatching 6 :=
  mkPlanarSix sixLong2Fun (fun a ↦ by fin_cases a <;> decide) (by decide) (by decide)

private lemma six_matchings_distinct :
    sixAlt0 ≠ sixAlt1 ∧ sixAlt0 ≠ sixLong0 ∧ sixAlt0 ≠ sixLong1 ∧ sixAlt0 ≠ sixLong2 ∧
    sixAlt1 ≠ sixLong0 ∧ sixAlt1 ≠ sixLong1 ∧ sixAlt1 ≠ sixLong2 ∧
    sixLong0 ≠ sixLong1 ∧ sixLong0 ≠ sixLong2 ∧ sixLong1 ≠ sixLong2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro h <;>
    have h' := congrArg (fun M : TauCeti.PlanarMatching 6 ↦ (M.1.val 0, M.1.val 1, M.1.val 2)) h <;>
    revert h' <;> decide

private lemma sum_planarMatching_six {α : Type*} [AddCommMonoid α]
    (f : TauCeti.PlanarMatching 6 → α) :
    ∑ M : TauCeti.PlanarMatching 6, f M =
      f sixAlt0 + f sixAlt1 + f sixLong0 + f sixLong1 + f sixLong2 := by
  obtain ⟨h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩ := six_matchings_distinct
  have huniv : (Finset.univ : Finset (TauCeti.PlanarMatching 6)) =
      {sixAlt0, sixAlt1, sixLong0, sixLong1, sixLong2} := by
    symm
    refine Finset.eq_univ_of_card _ ?_
    have hcard5 : Fintype.card (TauCeti.PlanarMatching 6) = 5 := by
      rw [← Fintype.card_congr (TauCeti.HalfDiagram.zeroEquivPlanarMatching 6),
        TauCeti.card_halfDiagram, show (6 : ℕ) = 2 * 3 by rfl, TauCeti.halfCount_two_mul_zero,
        catalan_eq_centralBinom_div]
      decide
    rw [hcard5]
    simp [Finset.card_insert_of_notMem, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34]
  rw [huniv]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    h01, h02, h03, h04, h12, h13, h14, h23, h24, h34, or_self, not_false_eq_true]
  abel

private def hulthenSignSix (p : Fin 6 → Fin 6) (x : Fin 6 → Bool) : ℤ :=
  if ∀ α : Fin 6, α < p α → x α ≠ x (p α) then
    ∏ α : Fin 6, if α < p α ∧ x (p α) = true then (-1 : ℤ) else 1
  else 0

private def sixAltSignSum (x : Fin 6 → Bool) : ℤ :=
  hulthenSignSix sixAlt0Fun x + hulthenSignSix sixAlt1Fun x

private def sixLongSignSum (x : Fin 6 → Bool) : ℤ :=
  hulthenSignSix sixLong0Fun x + hulthenSignSix sixLong1Fun x + hulthenSignSix sixLong2Fun x

private lemma hulthenSingletVec_six_ofLp_eq {M : TauCeti.PlanarMatching 6} {p : Fin 6 → Fin 6}
    (hp : (M.1.val : Fin 6 → Fin 6) = p) (x : Fin 6 → Bool) :
    (hulthenSingletVec M).ofLp x = ((Real.sqrt 2 : ℂ)⁻¹) ^ 3 * (hulthenSignSix p x : ℂ) := by
  rw [hulthenSingletVec_apply, hulthenSignSix, ← hp]
  set D := (TauCeti.HalfDiagram.zeroEquivPlanarMatching 6).symm M
  have hD : D.val = M.1.val := TauCeti.HalfDiagram.zeroEquivPlanarMatching_symm_apply_val M
  have hcard : (leftEndpoints D).card = 3 := by rw [card_leftEndpoints]
  split_ifs with hcond
  · rw [hcard]; congr 1
    have hfilt : (leftEndpoints D).filter (fun α ↦ x (M.1.val α) = true) =
        Finset.univ.filter (fun α : Fin 6 ↦ α < M.1.val α ∧ x (M.1.val α) = true) := by
      ext α; simp [mem_leftEndpoints, hD]
    rw [hfilt, Int.cast_prod]
    trans (∏ α : Fin 6, if α < M.1.val α ∧ x (M.1.val α) = true then (-1 : ℂ) else 1)
    · rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    · exact Finset.prod_congr rfl fun α _ ↦ by split_ifs <;> simp
  · simp

private lemma sixAltVec_ofLp (x : Fin 6 → Bool) :
    (hulthenSingletVec sixAlt0 + hulthenSingletVec sixAlt1).ofLp x =
      ((Real.sqrt 2 : ℂ)⁻¹) ^ 3 * (sixAltSignSum x : ℂ) := by
  rw [WithLp.ofLp_add, Pi.add_apply,
    hulthenSingletVec_six_ofLp_eq (M := sixAlt0) (p := sixAlt0Fun) (funext fun _ ↦ rfl),
    hulthenSingletVec_six_ofLp_eq (M := sixAlt1) (p := sixAlt1Fun) (funext fun _ ↦ rfl)]
  simp only [sixAltSignSum, Int.cast_add]; ring

private lemma sixLongVec_ofLp (x : Fin 6 → Bool) :
    (hulthenSingletVec sixLong0 + hulthenSingletVec sixLong1 + hulthenSingletVec sixLong2).ofLp x =
      ((Real.sqrt 2 : ℂ)⁻¹) ^ 3 * (sixLongSignSum x : ℂ) := by
  rw [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_add, Pi.add_apply,
    hulthenSingletVec_six_ofLp_eq (M := sixLong0) (p := sixLong0Fun) (funext fun _ ↦ rfl),
    hulthenSingletVec_six_ofLp_eq (M := sixLong1) (p := sixLong1Fun) (funext fun _ ↦ rfl),
    hulthenSingletVec_six_ofLp_eq (M := sixLong2) (p := sixLong2Fun) (funext fun _ ↦ rfl)]
  simp only [sixLongSignSum, Int.cast_add]; ring

private lemma ringHamiltonian_six_ofLp_of_int {ψ : QubitSpace 6} {f : (Fin 6 → Bool) → ℤ}
    (hψ : ∀ x : Fin 6 → Bool, ψ.ofLp x = ((Real.sqrt 2 : ℂ)⁻¹) ^ 3 * (f x : ℂ))
    (x : Fin 6 → Bool) :
    (ringHamiltonian 6 ψ).ofLp x =
      ((Real.sqrt 2 : ℂ)⁻¹) ^ 3 * (1 / 2 : ℂ) *
        ((∑ α : Fin 6, (f x - f (x ∘ Equiv.swap α (finRotate 6 α))) : ℤ) : ℂ) := by
  rw [ringHamiltonian_def, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply, Int.cast_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [heisenbergBond_eq_half_sub_permOp (finRotate_ne_self (by omega) α)]
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, PiLp.smul_apply,
    PiLp.sub_apply, smul_eq_mul, permOp_apply, hψ, Int.cast_sub]
  ring

private lemma ringHamiltonian_six_orbits :
    ringHamiltonian 6 (hulthenSingletVec sixAlt0 + hulthenSingletVec sixAlt1) =
      (3 : ℂ) • (hulthenSingletVec sixAlt0 + hulthenSingletVec sixAlt1) -
        (hulthenSingletVec sixLong0 + hulthenSingletVec sixLong1 + hulthenSingletVec sixLong2) ∧
    ringHamiltonian 6
        (hulthenSingletVec sixLong0 + hulthenSingletVec sixLong1 + hulthenSingletVec sixLong2) =
      (2 : ℂ) •
          (hulthenSingletVec sixLong0 + hulthenSingletVec sixLong1 + hulthenSingletVec sixLong2) -
        (3 : ℂ) • (hulthenSingletVec sixAlt0 + hulthenSingletVec sixAlt1) := by
  have hvec : ∀ x : Fin 6 → Bool, x = ![x 0, x 1, x 2, x 3, x 4, x 5] := fun x ↦ by
    funext i; fin_cases i <;> rfl
  have hint1 : ∀ b0 b1 b2 b3 b4 b5 : Bool,
      let x : Fin 6 → Bool := ![b0, b1, b2, b3, b4, b5]
      ∑ α : Fin 6, (sixAltSignSum x - sixAltSignSum (x ∘ Equiv.swap α (finRotate 6 α))) =
        6 * sixAltSignSum x - 2 * sixLongSignSum x := by decide
  have hint2 : ∀ b0 b1 b2 b3 b4 b5 : Bool,
      let x : Fin 6 → Bool := ![b0, b1, b2, b3, b4, b5]
      ∑ α : Fin 6, (sixLongSignSum x - sixLongSignSum (x ∘ Equiv.swap α (finRotate 6 α))) =
        4 * sixLongSignSum x - 6 * sixAltSignSum x := by decide
  refine ⟨?_, ?_⟩
  · ext x
    have hx : ∑ α : Fin 6, (sixAltSignSum x - sixAltSignSum (x ∘ Equiv.swap α (finRotate 6 α))) =
        6 * sixAltSignSum x - 2 * sixLongSignSum x := by
      rw [hvec x]; exact hint1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
    rw [ringHamiltonian_six_ofLp_of_int sixAltVec_ofLp x, hx]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, sixAltVec_ofLp, sixLongVec_ofLp,
      Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    ring
  · ext x
    have hx : ∑ α : Fin 6, (sixLongSignSum x - sixLongSignSum (x ∘ Equiv.swap α (finRotate 6 α))) =
        4 * sixLongSignSum x - 6 * sixAltSignSum x := by
      rw [hvec x]; exact hint2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
    rw [ringHamiltonian_six_ofLp_of_int sixLongVec_ofLp x, hx]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, sixAltVec_ofLp, sixLongVec_ofLp,
      Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    ring

private noncomputable def sixGroundCoeffs : TauCeti.PlanarMatching 6 → ℝ :=
  fun M ↦ if M = sixAlt0 ∨ M = sixAlt1 then (Real.sqrt 13 - 1) / 2 else 1

private lemma sixGroundCoeffs_pos (M : TauCeti.PlanarMatching 6) : 0 < sixGroundCoeffs M := by
  unfold sixGroundCoeffs
  split_ifs
  · have hlt : (1 : ℝ) < Real.sqrt 13 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  · exact zero_lt_one

private lemma sixGroundTrial_eq :
    (∑ M : TauCeti.PlanarMatching 6, (sixGroundCoeffs M : ℂ) • hulthenSingletVec M) =
      (((Real.sqrt 13 - 1) / 2 : ℝ) : ℂ) •
          (hulthenSingletVec sixAlt0 + hulthenSingletVec sixAlt1) +
        (hulthenSingletVec sixLong0 + hulthenSingletVec sixLong1 + hulthenSingletVec sixLong2) := by
  obtain ⟨-, h02, h03, h04, h12, h13, h14, -, -, -⟩ := six_matchings_distinct
  rw [sum_planarMatching_six]
  simp only [sixGroundCoeffs, true_or, or_true, ↓reduceIte, h02.symm, h03.symm, h04.symm,
    h12.symm, h13.symm, h14.symm, or_self, Complex.ofReal_one, one_smul]
  module

private lemma sixGroundTrial_eigenvector :
    ringHamiltonian 6 (∑ M : TauCeti.PlanarMatching 6,
        (sixGroundCoeffs M : ℂ) • hulthenSingletVec M) =
      (((5 - Real.sqrt 13) / 2 : ℝ) : ℂ) •
        ∑ M : TauCeti.PlanarMatching 6, (sixGroundCoeffs M : ℂ) • hulthenSingletVec M := by
  obtain ⟨hAlt, hLong⟩ := ringHamiltonian_six_orbits
  set α : ℂ := (((Real.sqrt 13 - 1) / 2 : ℝ) : ℂ)
  set E : ℂ := (((5 - Real.sqrt 13) / 2 : ℝ) : ℂ)
  set Aalt : QubitSpace 6 := hulthenSingletVec sixAlt0 + hulthenSingletVec sixAlt1
  set Along : QubitSpace 6 :=
    hulthenSingletVec sixLong0 + hulthenSingletVec sixLong1 + hulthenSingletVec sixLong2
  have hsq : (Real.sqrt 13 : ℂ) ^ 2 = 13 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)
  have hc1 : (3 : ℂ) * α - 3 = E * α := by
    simp only [α, E]; push_cast; linear_combination (1 / 4 : ℂ) * hsq
  have hc2 : -α + 2 = E := by simp only [α, E]; push_cast; ring
  rw [sixGroundTrial_eq, map_add, map_smul, hAlt, hLong]
  calc α • ((3 : ℂ) • Aalt - Along) + ((2 : ℂ) • Along - (3 : ℂ) • Aalt)
      = ((3 : ℂ) * α - 3) • Aalt + (-α + 2) • Along := by module
    _ = (E * α) • Aalt + E • Along := by rw [hc1, hc2]
    _ = E • (α • Aalt + Along) := by module

/-- Exact six-site singlet ground-state energy:
$E_{\min}^{\mathrm{FM}}(0; T_6) = \frac{5 - \sqrt{13}}{2}$. -/
theorem ringMinEnergy_six_zero : ringMinEnergy 6 0 = (5 - Real.sqrt 13) / 2 :=
  (ringMinEnergy_eq_of_positive_hulthen_eigenvector (by decide : Even 6) (by omega : 2 ≤ 6)
    sixGroundCoeffs_pos sixGroundTrial_eigenvector).1

/-- Strict bound $E_{\min}^{\mathrm{FM}}(0; T_6) < 6/4$ showing the numerator
$\frac{L}{4} - E_{\min}^{\mathrm{FM}}(0; T_L)$ in Corollary `cor:SMA` is strictly positive at
$L = 6$. -/
theorem ringMinEnergy_six_zero_lt_quarter : ringMinEnergy 6 0 < (6 : ℝ) / 4 := by
  rw [ringMinEnergy_six_zero]
  have h4 : (2 : ℝ) = Real.sqrt 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlt : (2 : ℝ) < Real.sqrt 13 := h4 ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private lemma six_fourierPhase_re :
    (fourierPhase 6 1 (0 : Fin 6)).re = 1 / 2 ∧
    (fourierPhase 6 1 (1 : Fin 6)).re = -(1 / 2) ∧
    (fourierPhase 6 1 (2 : Fin 6)).re = -1 ∧
    (fourierPhase 6 1 (3 : Fin 6)).re = -(1 / 2) := by
  have hre : ∀ k : ℕ, (hk : k < 6) → (fourierPhase 6 1 ⟨k, hk⟩).re =
      Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) / 6) := fun k hk ↦ by
    simp only [fourierPhase_def, Int.cast_one, Nat.cast_ofNat]
    have harg : 2 * Real.pi * Complex.I * 1 * ((k + 1 : ℕ) : ℂ) / 6 =
        ((2 * Real.pi * ((k + 1 : ℕ) : ℝ) / 6 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (fourierPhase 6 1 ⟨0, by omega⟩).re = _
    rw [hre 0 (by omega), show 2 * Real.pi * ((0 + 1 : ℕ) : ℝ) / 6 = Real.pi / 3 by
      push_cast; ring, Real.cos_pi_div_three]
  · change (fourierPhase 6 1 ⟨1, by omega⟩).re = _
    rw [hre 1 (by omega), show 2 * Real.pi * ((1 + 1 : ℕ) : ℝ) / 6 = Real.pi - Real.pi / 3 by
      push_cast; ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  · change (fourierPhase 6 1 ⟨2, by omega⟩).re = _
    rw [hre 2 (by omega), show 2 * Real.pi * ((2 + 1 : ℕ) : ℝ) / 6 = Real.pi by
      push_cast; ring, Real.cos_pi]
  · change (fourierPhase 6 1 ⟨3, by omega⟩).re = _
    rw [hre 3 (by omega), show 2 * Real.pi * ((3 + 1 : ℕ) : ℝ) / 6 = Real.pi / 3 + Real.pi by
      push_cast; ring, Real.cos_add_pi, Real.cos_pi_div_three]

/-- Non-vacuity of the $L = 6$, momentum $\ell = 1$ single-mode-approximation trial state:
$\widehat{S}^+_1 \Theta_6 \neq 0$, verifying $Z_6(1) = \|\widehat{S}^+_1 \Theta_6\|^2 > 0$ in
Corollary `cor:SMA`. -/
theorem widehatSpinPlus_one_singletGroundState_six_ne_zero :
    widehatSpinPlus 6 1 (singletGroundState (by decide : Even 6)) ≠ 0 := by
  have h6 : Even 6 := by decide
  obtain ⟨-, c, -, htrial⟩ :=
    ringMinEnergy_eq_of_positive_hulthen_eigenvector h6 (by omega : 2 ≤ 6) sixGroundCoeffs_pos
      sixGroundTrial_eigenvector
  set v : QubitSpace 6 :=
    ∑ M : TauCeti.PlanarMatching 6, (sixGroundCoeffs M : ℂ) • hulthenSingletVec M
  suffices hv_ne : widehatSpinPlus 6 1 v ≠ 0 by
    intro h0; rw [htrial, map_smul, h0, smul_zero] at hv_ne; exact hv_ne rfl
  let x : Fin 6 → Bool := ![false, false, false, false, true, true]
  set a : ℝ := (Real.sqrt 13 - 1) / 2
  set s : ℝ := (Real.sqrt 2)⁻¹ ^ 3
  have hsc : ((s : ℝ) : ℂ) = ((Real.sqrt 2 : ℂ)⁻¹) ^ 3 := by simp [s]
  have hv_expand : ∀ y : Fin 6 → Bool, v.ofLp y =
      ((s : ℝ) : ℂ) * ((a : ℂ) * (sixAltSignSum y : ℂ) + (sixLongSignSum y : ℂ)) := fun y ↦ by
    dsimp only [v]
    rw [sixGroundTrial_eq, WithLp.ofLp_add, Pi.add_apply, PiLp.smul_apply, smul_eq_mul,
      sixAltVec_ofLp, sixLongVec_ofLp, ← hsc]
    ring
  have hsigns :
      sixAltSignSum (bitFlip (0 : Fin 6) x) = 0 ∧ sixLongSignSum (bitFlip (0 : Fin 6) x) = 1 ∧
      sixAltSignSum (bitFlip (1 : Fin 6) x) = 1 ∧ sixLongSignSum (bitFlip (1 : Fin 6) x) = -1 ∧
      sixAltSignSum (bitFlip (2 : Fin 6) x) = -1 ∧ sixLongSignSum (bitFlip (2 : Fin 6) x) = 1 ∧
      sixAltSignSum (bitFlip (3 : Fin 6) x) = 0 ∧ sixLongSignSum (bitFlip (3 : Fin 6) x) = -1 := by
    decide
  obtain ⟨ha0, hl0, ha1, hl1, ha2, hl2, ha3, hl3⟩ := hsigns
  have heval : (widehatSpinPlus 6 1 v).ofLp x =
      fourierPhase 6 1 0 * ((s : ℝ) : ℂ) +
      fourierPhase 6 1 1 * (((a - 1) * s : ℝ) : ℂ) +
      fourierPhase 6 1 2 * (((1 - a) * s : ℝ) : ℂ) +
      fourierPhase 6 1 3 * ((-s : ℝ) : ℂ) := by
    rw [widehatSpinPlus_def, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
      Fin.sum_univ_six]
    simp only [LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, spinPlus_apply,
      show x 0 = false from rfl, show x 1 = false from rfl, show x 2 = false from rfl,
      show x 3 = false from rfl, show x 4 = true from rfl, show x 5 = true from rfl,
      Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero, hv_expand, ha0, hl0, ha1, hl1, ha2, hl2,
      ha3, hl3]
    push_cast; ring
  obtain ⟨hf0, hf1, hf2, hf3⟩ := six_fourierPhase_re
  have hre : ((widehatSpinPlus 6 1 v).ofLp x).re = (1 + a) * s / 2 := by
    rw [heval]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, hf0, hf1, hf2, hf3]
    ring
  have ha_pos : 0 < a := by
    have hlt : (1 : ℝ) < Real.sqrt 13 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    dsimp only [a]; linarith
  have hs_pos : 0 < s := pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))) 3
  have hre_pos : 0 < ((widehatSpinPlus 6 1 v).ofLp x).re := by rw [hre]; positivity
  intro h0; rw [h0] at hre_pos; simp at hre_pos

end SixSiteSingletWitness

end Papers.arxiv_2307_12773
