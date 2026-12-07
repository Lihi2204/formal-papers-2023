module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Manfredini, Stefano Pagliarani,
   Sergio Polidoro, "Intrinsic H\"older spaces for fractional kinetic operators",
   arXiv:2309.16350 (v2), https://arxiv.org/abs/2309.16350, DOI:
   https://doi.org/10.1007/s00028-025-01062-0. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_16350.IntrinsicHolder
public import Papers.arxiv_2309_16350.KolmogorovConnect
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Topology.Compactness.Compact

/-!
# Local Intrinsic Hölder Spaces and Boundary Exit Radii on Kolmogorov Groups

Formalization of Section 5 (boundary exit radii $\delta_z, \delta_{\Omega_0}$, Definitions 13–14,
inhomogeneous local norm $\|u\|_{\widetilde{C}^\alpha(K)}$, and base-regime local spatial Hölder
and continuity estimates via Lemma 17) of Manfredini–Pagliarani–Polidoro (`arXiv:2309.16350v2`),
under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_16350

open Filter KineticTransport Metric Set Topology
open scoped NNReal

/-! ### 1. Topology and Flow Properties on `KolmogorovGroup` -/

section TopologyAndFlows

/-- Product topology on `KolmogorovGroup B` induced from `ℝ × W`. -/
scoped instance instTopologicalSpaceKolmogorovGroup {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [CompleteSpace W] (B : W →L[ℝ] W) :
    TopologicalSpace (KolmogorovGroup B) :=
  TopologicalSpace.induced (KolmogorovGroup.equivProd B) inferInstance

/-- Canonical homeomorphism between `KolmogorovGroup B` and `ℝ × W`. -/
def homeomorphProdKolmogorovGroup {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [CompleteSpace W] (B : W →L[ℝ] W) :
    KolmogorovGroup B ≃ₜ ℝ × W where
  toEquiv := KolmogorovGroup.equivProd B
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

@[simp] theorem homeomorphProdKolmogorovGroup_apply {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [CompleteSpace W] (B : W →L[ℝ] W) (z : KolmogorovGroup B) :
    homeomorphProdKolmogorovGroup B z = (z.t, z.ξ) := by
  rw [homeomorphProdKolmogorovGroup]; rfl

@[simp] theorem homeomorphProdKolmogorovGroup_symm_apply {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [CompleteSpace W] (B : W →L[ℝ] W) (p : ℝ × W) :
    (homeomorphProdKolmogorovGroup B).symm p = ⟨p.1, p.2⟩ := by
  rw [homeomorphProdKolmogorovGroup]; rfl

theorem continuous_kolmogorovGroup_t {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [CompleteSpace W] (B : W →L[ℝ] W) :
    Continuous (KolmogorovGroup.t : KolmogorovGroup B → ℝ) :=
  continuous_fst.comp (homeomorphProdKolmogorovGroup B).continuous

theorem continuous_kolmogorovGroup_ξ {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [CompleteSpace W] (B : W →L[ℝ] W) :
    Continuous (KolmogorovGroup.ξ : KolmogorovGroup B → W) :=
  continuous_snd.comp (homeomorphProdKolmogorovGroup B).continuous

private theorem continuous_kolmogorovGroup_mk {X W : Type*} [TopologicalSpace X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] (B : W →L[ℝ] W)
    {ft : X → ℝ} {fξ : X → W} (ht : Continuous ft) (hξ : Continuous fξ) :
    Continuous (fun a ↦ (⟨ft a, fξ a⟩ : KolmogorovGroup B)) :=
  (homeomorphProdKolmogorovGroup B).symm.continuous.comp (ht.prodMk hξ)

theorem expYB_add {d : ℕ} (B : BlockDrift d) (σ τ : ℝ) (z : KolmogorovGroup B.toCLM) :
    expYB B (σ + τ) z = expYB B τ (expYB B σ z) := KolmogorovGroup.expYB_add σ τ z

theorem expZB_add {d : ℕ} (B : BlockDrift d) (h : VecSpace d) (σ τ : ℝ)
    (z : KolmogorovGroup B.toCLM) : expZB B h (σ + τ) z = expZB B h τ (expZB B h σ z) := by
  ext <;> simp [add_smul, add_assoc]

theorem expXB_add {d : ℕ} (B : BlockDrift d) (h : VecSpace d) (σ τ : ℝ)
    (z : KolmogorovGroup B.toCLM) : expXB B h (σ + τ) z = expXB B h τ (expXB B h σ z) := by
  ext <;> simp [add_smul, add_assoc]

@[simp] theorem expYB_zero {d : ℕ} (B : BlockDrift d) (z : KolmogorovGroup B.toCLM) :
    expYB B 0 z = z := KolmogorovGroup.expYB_zero z

@[simp] theorem expZB_zero {d : ℕ} (B : BlockDrift d) (h : VecSpace d)
    (z : KolmogorovGroup B.toCLM) : expZB B h 0 z = z := by ext <;> simp

theorem continuous_expYB {d : ℕ} (B : BlockDrift d) :
    Continuous (fun p : ℝ × KolmogorovGroup B.toCLM ↦ expYB B p.1 p.2) := by
  let : NormedAlgebra ℚ ((VecSpace d × VecSpace d) →L[ℝ] (VecSpace d × VecSpace d)) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  refine continuous_kolmogorovGroup_mk B.toCLM
    (((continuous_kolmogorovGroup_t B.toCLM).comp continuous_snd).add continuous_fst) ?_
  have hexp : Continuous (fun τ : ℝ ↦ NormedSpace.exp (τ • B.toCLM)) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  exact isBoundedBilinearMap_apply.continuous.comp
    ((hexp.comp continuous_fst).prodMk
      ((continuous_kolmogorovGroup_ξ B.toCLM).comp continuous_snd))

theorem continuous_expZB {d : ℕ} (B : BlockDrift d) (h : VecSpace d) :
    Continuous (fun p : ℝ × KolmogorovGroup B.toCLM ↦ expZB B h p.1 p.2) := by
  refine continuous_kolmogorovGroup_mk B.toCLM
    ((continuous_kolmogorovGroup_t B.toCLM).comp continuous_snd) ?_
  have hξ : Continuous (fun p : ℝ × KolmogorovGroup B.toCLM ↦ p.2.ξ) :=
    (continuous_kolmogorovGroup_ξ B.toCLM).comp continuous_snd
  exact (continuous_fst.comp hξ).prodMk
    ((continuous_snd.comp hξ).add (continuous_fst.smul continuous_const))

end TopologyAndFlows

/-! ### 2. Boundary Exit Radii $\delta_z$ and $\delta_{\Omega_0}$ -/

section ExitRadius

variable {d : ℕ}

private def ExitRadiusSet (B : BlockDrift d) (Ω : Set (KolmogorovGroup B.toCLM))
    (z : KolmogorovGroup B.toCLM) : Set ℝ :=
  {δ : ℝ | 0 < δ ∧ δ ≤ 1 ∧ ∀ τ ∈ Set.Icc (-δ) δ,
    expYB B τ z ∈ Ω ∧ ∀ i : Fin d, expZB B (coordBasis i) τ z ∈ Ω}

/-- Boundary exit radius $\delta_z \in (0, 1]$ at $z \in \Omega$. -/
def exitRadius (B : BlockDrift d) (Ω : Set (KolmogorovGroup B.toCLM))
    (z : KolmogorovGroup B.toCLM) : ℝ := sSup (ExitRadiusSet B Ω z)

theorem exitRadius_def (B : BlockDrift d) (Ω : Set (KolmogorovGroup B.toCLM))
    (z : KolmogorovGroup B.toCLM) :
    exitRadius B Ω z = sSup {δ : ℝ | 0 < δ ∧ δ ≤ 1 ∧ ∀ τ ∈ Set.Icc (-δ) δ,
      expYB B τ z ∈ Ω ∧ ∀ i : Fin d, expZB B (coordBasis i) τ z ∈ Ω} := by
  rw [exitRadius]; rfl

private lemma bddAbove_exitRadiusSet (B : BlockDrift d) (Ω : Set (KolmogorovGroup B.toCLM))
    (z : KolmogorovGroup B.toCLM) : BddAbove (ExitRadiusSet B Ω z) := ⟨1, fun _ h ↦ h.2.1⟩

theorem exitRadius_nonneg (B : BlockDrift d) (Ω : Set (KolmogorovGroup B.toCLM))
    (z : KolmogorovGroup B.toCLM) : 0 ≤ exitRadius B Ω z := Real.sSup_nonneg fun _ h ↦ h.1.le

theorem exitRadius_le_one (B : BlockDrift d) (Ω : Set (KolmogorovGroup B.toCLM))
    (z : KolmogorovGroup B.toCLM) : exitRadius B Ω z ≤ 1 :=
  Real.sSup_le (fun _ h ↦ h.2.1) zero_le_one

theorem exitRadius_pos {B : BlockDrift d} {Ω : Set (KolmogorovGroup B.toCLM)}
    (hΩ : IsOpen Ω) {z : KolmogorovGroup B.toCLM} (hz : z ∈ Ω) : 0 < exitRadius B Ω z := by
  have hcontY : Continuous (fun τ : ℝ ↦ expYB B τ z) :=
    (continuous_expYB B).comp (continuous_id.prodMk continuous_const)
  have hcontZ : ∀ i : Fin d, Continuous (fun τ : ℝ ↦ expZB B (coordBasis i) τ z) := fun i ↦
    (continuous_expZB B (coordBasis i)).comp (continuous_id.prodMk continuous_const)
  have hmemY : Ω ∈ nhds (expYB B 0 z) := by rw [expYB_zero]; exact hΩ.mem_nhds hz
  have hmemZ : ∀ i : Fin d, Ω ∈ nhds (expZB B (coordBasis i) 0 z) := fun i ↦ by
    rw [expZB_zero]; exact hΩ.mem_nhds hz
  have hev : ∀ᶠ τ : ℝ in nhds 0,
      expYB B τ z ∈ Ω ∧ ∀ i : Fin d, expZB B (coordBasis i) τ z ∈ Ω :=
    Filter.Eventually.and (ContinuousAt.preimage_mem_nhds hcontY.continuousAt hmemY)
      (Filter.eventually_all.mpr fun i ↦
        ContinuousAt.preimage_mem_nhds (hcontZ i).continuousAt (hmemZ i))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_ball.eventually_iff.mp hev
  let δ : ℝ := min 1 (r / 2); have hδ : 0 < δ := lt_min zero_lt_one (half_pos hr_pos)
  refine lt_of_lt_of_le hδ (le_csSup (bddAbove_exitRadiusSet B Ω z)
    ⟨hδ, min_le_left _ _, fun τ hτ ↦ hr_sub ?_⟩)
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
  have hδr : δ ≤ r / 2 := min_le_right _ _
  have habs : |τ| ≤ δ := abs_le.mpr hτ
  linarith

private lemma exitRadiusSet_nonempty_of_lt {B : BlockDrift d}
    {Ω : Set (KolmogorovGroup B.toCLM)} {z : KolmogorovGroup B.toCLM} {τ : ℝ}
    (hτ : |τ| < exitRadius B Ω z) : (ExitRadiusSet B Ω z).Nonempty := by
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  have h0 := lt_of_le_of_lt (abs_nonneg τ) hτ
  rw [exitRadius, hemp, Real.sSup_empty] at h0; exact lt_irrefl 0 h0

theorem expYB_mem_of_lt_exitRadius {B : BlockDrift d} {Ω : Set (KolmogorovGroup B.toCLM)}
    {z : KolmogorovGroup B.toCLM} {τ : ℝ} (hτ : |τ| < exitRadius B Ω z) : expYB B τ z ∈ Ω := by
  obtain ⟨δ, hδ, hτδ⟩ := exists_lt_of_lt_csSup (exitRadiusSet_nonempty_of_lt hτ) hτ
  exact (hδ.2.2 τ (abs_le.mp hτδ.le)).1

theorem expZB_mem_of_lt_exitRadius {B : BlockDrift d} {Ω : Set (KolmogorovGroup B.toCLM)}
    {z : KolmogorovGroup B.toCLM} (i : Fin d) {τ : ℝ} (hτ : |τ| < exitRadius B Ω z) :
    expZB B (coordBasis i) τ z ∈ Ω := by
  obtain ⟨δ, hδ, hτδ⟩ := exists_lt_of_lt_csSup (exitRadiusSet_nonempty_of_lt hτ) hτ
  exact (hδ.2.2 τ (abs_le.mp hτδ.le)).2 i

@[simp] theorem exitRadius_univ (B : BlockDrift d) (z : KolmogorovGroup B.toCLM) :
    exitRadius B Set.univ z = 1 :=
  le_antisymm (exitRadius_le_one B Set.univ z) (le_csSup (bddAbove_exitRadiusSet B Set.univ z)
    ⟨zero_lt_one, le_rfl, fun _ _ ↦ ⟨trivial, fun _ ↦ trivial⟩⟩)

/-- Uniform exit radius $\delta_{\Omega_0} = \inf_{z \in K} \delta_z$ on compact
$K \subseteq \Omega$. -/
def domainExitRadius (B : BlockDrift d) (Ω K : Set (KolmogorovGroup B.toCLM)) : ℝ :=
  sInf (exitRadius B Ω '' K)

theorem domainExitRadius_def (B : BlockDrift d) (Ω K : Set (KolmogorovGroup B.toCLM)) :
    domainExitRadius B Ω K = sInf (exitRadius B Ω '' K) := by
  rw [domainExitRadius]

private lemma bddBelow_exitRadius_image (B : BlockDrift d) (Ω K : Set (KolmogorovGroup B.toCLM)) :
    BddBelow (exitRadius B Ω '' K) := ⟨0, by rintro _ ⟨z, _, rfl⟩; exact exitRadius_nonneg B Ω z⟩

theorem domainExitRadius_nonneg (B : BlockDrift d) (Ω K : Set (KolmogorovGroup B.toCLM)) :
    0 ≤ domainExitRadius B Ω K :=
  Real.sInf_nonneg (by rintro _ ⟨z, _, rfl⟩; exact exitRadius_nonneg B Ω z)

theorem domainExitRadius_le_exitRadius (B : BlockDrift d)
    {Ω K : Set (KolmogorovGroup B.toCLM)} {z : KolmogorovGroup B.toCLM} (hz : z ∈ K) :
    domainExitRadius B Ω K ≤ exitRadius B Ω z :=
  csInf_le (bddBelow_exitRadius_image B Ω K) ⟨z, hz, rfl⟩

theorem domainExitRadius_le_one (B : BlockDrift d) {Ω K : Set (KolmogorovGroup B.toCLM)}
    (hK : K.Nonempty) : domainExitRadius B Ω K ≤ 1 := by
  obtain ⟨z, hz⟩ := hK; exact (domainExitRadius_le_exitRadius B hz).trans (exitRadius_le_one B Ω z)

theorem domainExitRadius_pos {B : BlockDrift d} {Ω K : Set (KolmogorovGroup B.toCLM)}
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKne : K.Nonempty) (hKΩ : K ⊆ Ω) :
    0 < domainExitRadius B Ω K := by
  have hnbhd : ∀ z₀ ∈ K, ∃ (U : Set (KolmogorovGroup B.toCLM)) (δ : ℝ),
      IsOpen U ∧ z₀ ∈ U ∧ 0 < δ ∧ ∀ z ∈ U, δ ≤ exitRadius B Ω z := by
    intro z₀ hz₀; have hpos := exitRadius_pos hΩ (hKΩ hz₀)
    obtain ⟨δ, hδ, _⟩ := exists_lt_of_lt_csSup
      (exitRadiusSet_nonempty_of_lt (by rw [abs_zero]; exact hpos)) (half_lt_self hpos)
    obtain ⟨IY, UY, _, hUY_open, hIY, hz₀UY, hsubY⟩ := generalized_tube_lemma isCompact_Icc
      isCompact_singleton (hΩ.preimage (continuous_expYB B)) fun p hp ↦ by
        have hp2 : p.2 = z₀ := hp.2
        rw [Set.mem_preimage, hp2]; exact (hδ.2.2 p.1 hp.1).1
    have htubeZ : ∀ i : Fin d, ∃ UZ : Set (KolmogorovGroup B.toCLM),
        IsOpen UZ ∧ z₀ ∈ UZ ∧ ∀ z ∈ UZ, ∀ τ ∈ Set.Icc (-δ) δ,
          expZB B (coordBasis i) τ z ∈ Ω := fun i ↦ by
      obtain ⟨IZ, UZ, _, hUZ_open, hIZ, hz₀UZ, hsubZ⟩ := generalized_tube_lemma isCompact_Icc
        isCompact_singleton (hΩ.preimage (continuous_expZB B (coordBasis i))) fun p hp ↦ by
          have hp2 : p.2 = z₀ := hp.2
          rw [Set.mem_preimage, hp2]; exact (hδ.2.2 p.1 hp.1).2 i
      exact ⟨UZ, hUZ_open, hz₀UZ rfl, fun z hz τ hτ ↦ by
        have hpZ : (τ, z) ∈ IZ ×ˢ UZ := ⟨hIZ hτ, hz⟩
        exact Set.mem_preimage.mp (hsubZ hpZ)⟩
    choose UZ hUZ_open hz₀UZ hUZ_sub using htubeZ
    refine ⟨UY ∩ ⋂ i : Fin d, UZ i, δ, hUY_open.inter (isOpen_iInter_of_finite hUZ_open),
      ⟨hz₀UY rfl, Set.mem_iInter.mpr hz₀UZ⟩, hδ.1, fun z hz ↦
        le_csSup (bddAbove_exitRadiusSet B Ω z) ⟨hδ.1, hδ.2.1, fun τ hτ ↦ ?_⟩⟩
    have hpY : (τ, z) ∈ IY ×ˢ UY := ⟨hIY hτ, hz.1⟩
    exact ⟨Set.mem_preimage.mp (hsubY hpY),
      fun i ↦ hUZ_sub i z (Set.mem_iInter.mp hz.2 i) τ hτ⟩
  choose U δ hU_open hz₀U hδ_pos hU_le using hnbhd
  classical
  let U' : KolmogorovGroup B.toCLM → Set (KolmogorovGroup B.toCLM) :=
    fun z₀ ↦ if h : z₀ ∈ K then U z₀ h else Set.univ
  have hU'_open : ∀ z₀ ∈ K, IsOpen (U' z₀) := fun z₀ hz₀ ↦ by
    simp only [U', hz₀, ↓reduceDIte]; exact hU_open z₀ hz₀
  have hU'_cov : K ⊆ ⋃ z₀ ∈ K, U' z₀ := fun z₀ hz₀ ↦
    Set.mem_iUnion₂.mpr ⟨z₀, hz₀, by
      simp only [U', hz₀, ↓reduceDIte]; exact hz₀U z₀ hz₀⟩
  obtain ⟨F, hFK, hFin, hcov⟩ := hK.elim_finite_subcover_image hU'_open hU'_cov
  let Fs := hFin.toFinset
  obtain ⟨z₁, hz₁⟩ := hKne; obtain ⟨z₂, hz₂F, _⟩ := Set.mem_iUnion₂.mp (hcov hz₁)
  have hFne : Fs.Nonempty := ⟨z₂, hFin.mem_toFinset.mpr hz₂F⟩
  let δ_min : ℝ := Fs.inf' hFne fun z₀ ↦ if h : z₀ ∈ K then δ z₀ h else 1
  have hδ_min_pos : 0 < δ_min := (Finset.lt_inf'_iff hFne).mpr fun z₀ hz₀Fs ↦ by
    have hz₀K := hFK (hFin.mem_toFinset.mp hz₀Fs)
    simp only [hz₀K, ↓reduceDIte]; exact hδ_pos z₀ hz₀K
  refine lt_of_lt_of_le hδ_min_pos (le_csInf ⟨_, z₁, hz₁, rfl⟩ ?_); rintro _ ⟨z, hzK, rfl⟩
  obtain ⟨z₀, hz₀F, hzU⟩ := Set.mem_iUnion₂.mp (hcov hzK)
  have hz₀K := hFK hz₀F
  have hz₀Fs : z₀ ∈ Fs := hFin.mem_toFinset.mpr hz₀F
  simp only [U', hz₀K, ↓reduceDIte] at hzU
  exact ((Finset.inf'_le (f := fun w ↦ if h : w ∈ K then δ w h else 1) hz₀Fs).trans_eq
    (by simp only [hz₀K, ↓reduceDIte])).trans (hU_le z₀ hz₀K z hzU)

theorem expYB_mem_of_lt_domainExitRadius {B : BlockDrift d}
    {Ω K : Set (KolmogorovGroup B.toCLM)} {z : KolmogorovGroup B.toCLM} (hz : z ∈ K) {τ : ℝ}
    (hτ : |τ| < domainExitRadius B Ω K) : expYB B τ z ∈ Ω :=
  expYB_mem_of_lt_exitRadius (lt_of_lt_of_le hτ (domainExitRadius_le_exitRadius B hz))

theorem expZB_mem_of_lt_domainExitRadius {B : BlockDrift d}
    {Ω K : Set (KolmogorovGroup B.toCLM)} {z : KolmogorovGroup B.toCLM} (hz : z ∈ K) (i : Fin d)
    {τ : ℝ} (hτ : |τ| < domainExitRadius B Ω K) : expZB B (coordBasis i) τ z ∈ Ω :=
  expZB_mem_of_lt_exitRadius i (lt_of_lt_of_le hτ (domainExitRadius_le_exitRadius B hz))

@[simp] theorem domainExitRadius_univ (B : BlockDrift d) {K : Set (KolmogorovGroup B.toCLM)}
    (hK : K.Nonempty) : domainExitRadius B Set.univ K = 1 :=
  le_antisymm (domainExitRadius_le_one B hK)
    (le_csInf (hK.image _) (by rintro _ ⟨z, _, rfl⟩; rw [exitRadius_univ]))

end ExitRadius

/-! ### 3. Local Directional and Recursive Intrinsic Hölder Spaces (`def:C_alpha_spaces_local`) -/

section LocalHolderSpaces

variable {d : ℕ}

/-- Velocity coordinate partial derivative $Z_{B, i} u = Z_{B, e_i} u$. -/
def ZBiDeriv (B : BlockDrift d) (i : Fin d) (u : KolmogorovGroup B.toCLM → ℝ) :
    KolmogorovGroup B.toCLM → ℝ := ZBDeriv B (coordBasis i) u

theorem ZBiDeriv_def (B : BlockDrift d) (i : Fin d) (u : KolmogorovGroup B.toCLM → ℝ) :
    ZBiDeriv B i u = ZBDeriv B (coordBasis i) u := by
  rw [ZBiDeriv]

@[simp] theorem ZBiDeriv_apply (B : BlockDrift d) (i : Fin d) (u : KolmogorovGroup B.toCLM → ℝ)
    (z : KolmogorovGroup B.toCLM) :
    ZBiDeriv B i u z = ZBDeriv B (coordBasis i) u z := by
  rw [ZBiDeriv]

private def LocalFlowSet (B : BlockDrift d) (Ω K : Set (KolmogorovGroup B.toCLM))
    (flow : ℝ → KolmogorovGroup B.toCLM → KolmogorovGroup B.toCLM) (exp : ℝ)
    (u : KolmogorovGroup B.toCLM → ℝ) : Set ℝ :=
  {r : ℝ | ∃ z ∈ K, ∃ τ : ℝ, 0 < |τ| ∧ |τ| < domainExitRadius B Ω K ∧
    r = |u (flow τ z) - u z| / |τ| ^ exp}

private lemma localFlowSeminorm_nonneg (B : BlockDrift d) (Ω K : Set (KolmogorovGroup B.toCLM))
    (flow : ℝ → KolmogorovGroup B.toCLM → KolmogorovGroup B.toCLM) (exp : ℝ)
    (u : KolmogorovGroup B.toCLM → ℝ) : 0 ≤ sSup (LocalFlowSet B Ω K flow exp u) :=
  Real.sSup_nonneg (by rintro _ ⟨_, _, _, _, _, rfl⟩; positivity)

private lemma abs_flow_sub_le_local {B : BlockDrift d} {Ω K : Set (KolmogorovGroup B.toCLM)}
    {flow : ℝ → KolmogorovGroup B.toCLM → KolmogorovGroup B.toCLM}
    (h0 : ∀ z, flow 0 z = z) {exp : ℝ} (hexp : exp ≠ 0) {u : KolmogorovGroup B.toCLM → ℝ}
    (hbdd : BddAbove (LocalFlowSet B Ω K flow exp u)) {z : KolmogorovGroup B.toCLM} (hz : z ∈ K)
    {τ : ℝ} (hτ : |τ| < domainExitRadius B Ω K) :
    |u (flow τ z) - u z| ≤ sSup (LocalFlowSet B Ω K flow exp u) * |τ| ^ exp := by
  by_cases hτ0 : τ = 0
  · subst hτ0; simp [h0, Real.zero_rpow hexp]
  · have hpos : 0 < |τ| := abs_pos.mpr hτ0
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hpos exp)).mp (le_csSup hbdd ⟨z, hz, τ, hpos, hτ, rfl⟩)

/-- Local directional Hölder seminorm $\|u\|_{C^a_{Z_i}(K)}$. -/
def localZHolderSeminorm (B : BlockDrift d) (Ω K : Set (KolmogorovGroup B.toCLM)) (i : Fin d)
    (a : ℝ) (u : KolmogorovGroup B.toCLM → ℝ) : ℝ :=
  sSup (LocalFlowSet B Ω K (expZB B (coordBasis i)) a u)

theorem localZHolderSeminorm_def (B : BlockDrift d) (Ω K : Set (KolmogorovGroup B.toCLM))
    (i : Fin d) (a : ℝ) (u : KolmogorovGroup B.toCLM → ℝ) :
    localZHolderSeminorm B Ω K i a u =
      sSup {r : ℝ | ∃ z ∈ K, ∃ τ : ℝ, 0 < |τ| ∧ |τ| < domainExitRadius B Ω K ∧
        r = |u (expZB B (coordBasis i) τ z) - u z| / |τ| ^ a} := by
  rw [localZHolderSeminorm]; rfl

theorem localZHolderSeminorm_nonneg (B : BlockDrift d) (Ω K : Set (KolmogorovGroup B.toCLM))
    (i : Fin d) (a : ℝ) (u : KolmogorovGroup B.toCLM → ℝ) :
    0 ≤ localZHolderSeminorm B Ω K i a u := localFlowSeminorm_nonneg B Ω K _ a u

/-- Local directional Hölder membership $u \in C^a_{Z_i}(\Omega)$. -/
def InLocalZHolder (B : BlockDrift d) (Ω : Set (KolmogorovGroup B.toCLM)) (i : Fin d) (a : ℝ)
    (u : KolmogorovGroup B.toCLM → ℝ) : Prop :=
  ∀ K : Set (KolmogorovGroup B.toCLM), IsCompact K → K.Nonempty → K ⊆ Ω →
    BddAbove (LocalFlowSet B Ω K (expZB B (coordBasis i)) a u)

theorem inLocalZHolder_def (B : BlockDrift d) (Ω : Set (KolmogorovGroup B.toCLM)) (i : Fin d)
    (a : ℝ) (u : KolmogorovGroup B.toCLM → ℝ) :
    InLocalZHolder B Ω i a u =
      ∀ K : Set (KolmogorovGroup B.toCLM), IsCompact K → K.Nonempty → K ⊆ Ω →
        BddAbove {r : ℝ | ∃ z ∈ K, ∃ τ : ℝ, 0 < |τ| ∧ |τ| < domainExitRadius B Ω K ∧
          r = |u (expZB B (coordBasis i) τ z) - u z| / |τ| ^ a} := by
  rw [InLocalZHolder]; rfl

theorem abs_expZB_sub_le_localZHolderSeminorm {B : BlockDrift d}
    {Ω K : Set (KolmogorovGroup B.toCLM)} (hK : IsCompact K) (hKne : K.Nonempty) (hKΩ : K ⊆ Ω)
    {i : Fin d} {a : ℝ} (ha : 0 < a) {u : KolmogorovGroup B.toCLM → ℝ}
    (hu : InLocalZHolder B Ω i a u) {z : KolmogorovGroup B.toCLM} (hz : z ∈ K) {τ : ℝ}
    (hτ : |τ| < domainExitRadius B Ω K) :
    |u (expZB B (coordBasis i) τ z) - u z| ≤ localZHolderSeminorm B Ω K i a u * |τ| ^ a :=
  abs_flow_sub_le_local (expZB_zero B _) ha.ne' (hu K hK hKne hKΩ) hz hτ

/-- Local directional Hölder seminorm $\|u\|_{C^\alpha_Y(K)}$. -/
def localYHolderSeminorm (B : BlockDrift d) (Ω K : Set (KolmogorovGroup B.toCLM)) (θ α : ℝ)
    (u : KolmogorovGroup B.toCLM → ℝ) : ℝ :=
  sSup (LocalFlowSet B Ω K (expYB B) (α / θ) u)

theorem localYHolderSeminorm_def (B : BlockDrift d) (Ω K : Set (KolmogorovGroup B.toCLM))
    (θ α : ℝ) (u : KolmogorovGroup B.toCLM → ℝ) :
    localYHolderSeminorm B Ω K θ α u =
      sSup {r : ℝ | ∃ z ∈ K, ∃ τ : ℝ, 0 < |τ| ∧ |τ| < domainExitRadius B Ω K ∧
        r = |u (expYB B τ z) - u z| / |τ| ^ (α / θ)} := by
  rw [localYHolderSeminorm]; rfl

theorem localYHolderSeminorm_nonneg (B : BlockDrift d) (Ω K : Set (KolmogorovGroup B.toCLM))
    (θ α : ℝ) (u : KolmogorovGroup B.toCLM → ℝ) :
    0 ≤ localYHolderSeminorm B Ω K θ α u := localFlowSeminorm_nonneg B Ω K _ (α / θ) u

/-- Local directional Hölder membership $u \in C^\alpha_Y(\Omega)$. -/
def InLocalYHolder (B : BlockDrift d) (Ω : Set (KolmogorovGroup B.toCLM)) (θ α : ℝ)
    (u : KolmogorovGroup B.toCLM → ℝ) : Prop :=
  ∀ K : Set (KolmogorovGroup B.toCLM), IsCompact K → K.Nonempty → K ⊆ Ω →
    BddAbove (LocalFlowSet B Ω K (expYB B) (α / θ) u)

theorem inLocalYHolder_def (B : BlockDrift d) (Ω : Set (KolmogorovGroup B.toCLM)) (θ α : ℝ)
    (u : KolmogorovGroup B.toCLM → ℝ) :
    InLocalYHolder B Ω θ α u =
      ∀ K : Set (KolmogorovGroup B.toCLM), IsCompact K → K.Nonempty → K ⊆ Ω →
        BddAbove {r : ℝ | ∃ z ∈ K, ∃ τ : ℝ, 0 < |τ| ∧ |τ| < domainExitRadius B Ω K ∧
          r = |u (expYB B τ z) - u z| / |τ| ^ (α / θ)} := by
  rw [InLocalYHolder]; rfl

theorem abs_expYB_sub_le_localYHolderSeminorm {B : BlockDrift d}
    {Ω K : Set (KolmogorovGroup B.toCLM)} (hK : IsCompact K) (hKne : K.Nonempty) (hKΩ : K ⊆ Ω)
    {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α) {u : KolmogorovGroup B.toCLM → ℝ}
    (hu : InLocalYHolder B Ω θ α u) {z : KolmogorovGroup B.toCLM} (hz : z ∈ K) {τ : ℝ}
    (hτ : |τ| < domainExitRadius B Ω K) :
    |u (expYB B τ z) - u z| ≤ localYHolderSeminorm B Ω K θ α u * |τ| ^ (α / θ) :=
  abs_flow_sub_le_local (expYB_zero B) (div_pos hα hθ).ne' (hu K hK hKne hKΩ) hz hτ

private lemma ceil_div_sub_lt_loc {m c α : ℝ} (hm : 0 < m) (hc : m ≤ c) (hα : c < α) :
    Nat.ceil ((α - c) / m) < Nat.ceil (α / m) := by
  have hx : 0 < (α - c) / m := div_pos (sub_pos.mpr hα) hm
  have h1 : 1 ≤ c / m := (one_le_div hm).mpr hc
  have hsub : (α - c) / m ≤ α / m - 1 := by rw [sub_div]; linarith
  by_contra hle; push Not at hle
  have := Nat.ceil_lt_add_one hx.le; have := Nat.le_ceil (α / m)
  have : (Nat.ceil (α / m) : ℝ) ≤ (Nat.ceil ((α - c) / m) : ℝ) := Nat.cast_le.mpr hle; linarith

private lemma dec_YB {θ α : ℝ} (hθ0 : 0 < θ) (h : θ < α) :
    Nat.ceil ((α - θ) / min 1 θ) < Nat.ceil (α / min 1 θ) :=
  ceil_div_sub_lt_loc (lt_min zero_lt_one hθ0) (min_le_right 1 θ) h

private lemma dec_ZB {θ α : ℝ} (hθ0 : 0 < θ) (h : 1 < α) :
    Nat.ceil ((α - 1) / min 1 θ) < Nat.ceil (α / min 1 θ) :=
  ceil_div_sub_lt_loc (lt_min zero_lt_one hθ0) (min_le_left 1 θ) h

private abbrev LocalDiffYB (B : BlockDrift d) (Ω : Set (KolmogorovGroup B.toCLM))
    (u : KolmogorovGroup B.toCLM → ℝ) : Prop :=
  ∀ z ∈ Ω, DifferentiableAt ℝ (fun τ : ℝ ↦ u (expYB B τ z)) 0

private abbrev LocalDiffZB (B : BlockDrift d) (Ω : Set (KolmogorovGroup B.toCLM))
    (u : KolmogorovGroup B.toCLM → ℝ) : Prop :=
  ∀ (i : Fin d), ∀ z ∈ Ω, DifferentiableAt ℝ (fun τ : ℝ ↦ u (expZB B (coordBasis i) τ z)) 0

/-- Local intrinsic Hölder space $u \in C^\alpha(\Omega)$ (`def:C_alpha_spaces_local`). -/
def InLocalIntrinsicHolder (B : BlockDrift d) (Ω : Set (KolmogorovGroup B.toCLM)) (θ α : ℝ)
    (u : KolmogorovGroup B.toCLM → ℝ) : Prop :=
  if h : 0 < θ ∧ 0 < α then
    if h1 : α ≤ min 1 θ then
      InLocalYHolder B Ω θ α u ∧ ∀ i : Fin d, InLocalZHolder B Ω i α u
    else if h2 : α ≤ max 1 θ then
      if hθ : θ < 1 then
        LocalDiffYB B Ω u ∧ InLocalIntrinsicHolder B Ω θ (α - θ) (YBDeriv B u) ∧
          ∀ i : Fin d, InLocalZHolder B Ω i α u
      else
        InLocalYHolder B Ω θ α u ∧ LocalDiffZB B Ω u ∧
          ∀ i : Fin d, InLocalIntrinsicHolder B Ω θ (α - 1) (ZBiDeriv B i u)
    else
      LocalDiffYB B Ω u ∧ InLocalIntrinsicHolder B Ω θ (α - θ) (YBDeriv B u) ∧
        LocalDiffZB B Ω u ∧ ∀ i : Fin d, InLocalIntrinsicHolder B Ω θ (α - 1) (ZBiDeriv B i u)
  else False
termination_by Nat.ceil (α / min 1 θ)
decreasing_by all_goals first
  | exact dec_YB h.1 (lt_of_not_ge (min_eq_right hθ.le ▸ h1))
  | exact dec_ZB h.1 (lt_of_not_ge (min_eq_left (le_of_not_gt hθ) ▸ h1))
  | exact dec_YB h.1 (lt_of_le_of_lt (le_max_right 1 θ) (lt_of_not_ge h2))
  | exact dec_ZB h.1 (lt_of_le_of_lt (le_max_left 1 θ) (lt_of_not_ge h2))

/-- Local intrinsic Hölder seminorm $\|u\|_{C^\alpha(K)}$ (`def:C_alpha_spaces_local`). -/
def localIntrinsicHolderSeminorm (B : BlockDrift d) (Ω K : Set (KolmogorovGroup B.toCLM))
    (θ α : ℝ) (u : KolmogorovGroup B.toCLM → ℝ) : ℝ :=
  if _h : 0 < θ ∧ 0 < α then
    if _h1 : α ≤ min 1 θ then
      localYHolderSeminorm B Ω K θ α u + ∑ i : Fin d, localZHolderSeminorm B Ω K i α u
    else if _h2 : α ≤ max 1 θ then
      if _hθ : θ < 1 then
        localIntrinsicHolderSeminorm B Ω K θ (α - θ) (YBDeriv B u) +
          ∑ i : Fin d, localZHolderSeminorm B Ω K i α u
      else
        localYHolderSeminorm B Ω K θ α u +
          ∑ i : Fin d, localIntrinsicHolderSeminorm B Ω K θ (α - 1) (ZBiDeriv B i u)
    else
      localIntrinsicHolderSeminorm B Ω K θ (α - θ) (YBDeriv B u) +
        ∑ i : Fin d, localIntrinsicHolderSeminorm B Ω K θ (α - 1) (ZBiDeriv B i u)
  else 0
termination_by Nat.ceil (α / min 1 θ)
decreasing_by all_goals first
  | exact dec_YB _h.1 (lt_of_not_ge (min_eq_right _hθ.le ▸ _h1))
  | exact dec_ZB _h.1 (lt_of_not_ge (min_eq_left (le_of_not_gt _hθ) ▸ _h1))
  | exact dec_YB _h.1 (lt_of_le_of_lt (le_max_right 1 θ) (lt_of_not_ge _h2))
  | exact dec_ZB _h.1 (lt_of_le_of_lt (le_max_left 1 θ) (lt_of_not_ge _h2))

/-- Inhomogeneous local norm $\|u\|_{\widetilde{C}^\alpha(K)}$ obtained by adding
$\sup_{z \in K} |u(z)|$ at each recursive level. -/
def localInhomogeneousNorm (B : BlockDrift d) (Ω K : Set (KolmogorovGroup B.toCLM)) (θ α : ℝ)
    (u : KolmogorovGroup B.toCLM → ℝ) : ℝ :=
  if _h : 0 < θ ∧ 0 < α then
    sSup ((fun z ↦ |u z|) '' K) +
      if _h1 : α ≤ min 1 θ then
        localYHolderSeminorm B Ω K θ α u + ∑ i : Fin d, localZHolderSeminorm B Ω K i α u
      else if _h2 : α ≤ max 1 θ then
        if _hθ : θ < 1 then
          localInhomogeneousNorm B Ω K θ (α - θ) (YBDeriv B u) +
            ∑ i : Fin d, localZHolderSeminorm B Ω K i α u
        else
          localYHolderSeminorm B Ω K θ α u +
            ∑ i : Fin d, localInhomogeneousNorm B Ω K θ (α - 1) (ZBiDeriv B i u)
      else
        localInhomogeneousNorm B Ω K θ (α - θ) (YBDeriv B u) +
          ∑ i : Fin d, localInhomogeneousNorm B Ω K θ (α - 1) (ZBiDeriv B i u)
  else 0
termination_by Nat.ceil (α / min 1 θ)
decreasing_by all_goals first
  | exact dec_YB _h.1 (lt_of_not_ge (min_eq_right _hθ.le ▸ _h1))
  | exact dec_ZB _h.1 (lt_of_not_ge (min_eq_left (le_of_not_gt _hθ) ▸ _h1))
  | exact dec_YB _h.1 (lt_of_le_of_lt (le_max_right 1 θ) (lt_of_not_ge _h2))
  | exact dec_ZB _h.1 (lt_of_le_of_lt (le_max_left 1 θ) (lt_of_not_ge _h2))

private lemma loc_mid_lt_conds {θ α : ℝ} (hθ0 : 0 < θ) (hθ : θ < 1) (hα1 : θ < α) (hα2 : α ≤ 1) :
    (0 < θ ∧ 0 < α) ∧ ¬ (α ≤ min 1 θ) ∧ α ≤ max 1 θ ∧ θ < 1 :=
  ⟨⟨hθ0, lt_trans hθ0 hα1⟩, not_le.mpr (lt_of_le_of_lt (min_le_right 1 θ) hα1),
    le_trans hα2 (le_max_left 1 θ), hθ⟩

private lemma loc_mid_gt_conds {θ α : ℝ} (hθ : 1 < θ) (hα1 : 1 < α) (hα2 : α ≤ θ) :
    (0 < θ ∧ 0 < α) ∧ ¬ (α ≤ min 1 θ) ∧ α ≤ max 1 θ ∧ ¬ (θ < 1) :=
  ⟨⟨lt_trans zero_lt_one hθ, lt_trans zero_lt_one hα1⟩,
    not_le.mpr (lt_of_le_of_lt (min_le_left 1 θ) hα1), le_trans hα2 (le_max_right 1 θ), by linarith⟩

private lemma loc_gt_max_conds {θ α : ℝ} (hθ : 0 < θ) (hα : max 1 θ < α) :
    (0 < θ ∧ 0 < α) ∧ ¬ (α ≤ min 1 θ) ∧ ¬ (α ≤ max 1 θ) :=
  ⟨⟨hθ, lt_of_le_of_lt (le_trans zero_le_one (le_max_left 1 θ)) hα⟩,
    not_le.mpr (lt_of_le_of_lt (min_le_max : min (1 : ℝ) θ ≤ max 1 θ) hα), not_le.mpr hα⟩

theorem inLocalIntrinsicHolder_iff_le_min (B : BlockDrift d)
    (Ω : Set (KolmogorovGroup B.toCLM)) {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α)
    (h1 : α ≤ min 1 θ) (u : KolmogorovGroup B.toCLM → ℝ) :
    InLocalIntrinsicHolder B Ω θ α u ↔
      InLocalYHolder B Ω θ α u ∧ ∀ i : Fin d, InLocalZHolder B Ω i α u := by
  rw [InLocalIntrinsicHolder]; simp [hθ, hα, h1]

theorem localIntrinsicHolderSeminorm_eq_le_min (B : BlockDrift d)
    (Ω K : Set (KolmogorovGroup B.toCLM)) {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α)
    (h1 : α ≤ min 1 θ) (u : KolmogorovGroup B.toCLM → ℝ) :
    localIntrinsicHolderSeminorm B Ω K θ α u =
      localYHolderSeminorm B Ω K θ α u + ∑ i : Fin d, localZHolderSeminorm B Ω K i α u := by
  rw [localIntrinsicHolderSeminorm]; simp [hθ, hα, h1]

theorem inLocalIntrinsicHolder_iff_mid_lt (B : BlockDrift d)
    (Ω : Set (KolmogorovGroup B.toCLM)) {θ α : ℝ} (hθ0 : 0 < θ) (hθ : θ < 1)
    (hα1 : θ < α) (hα2 : α ≤ 1) (u : KolmogorovGroup B.toCLM → ℝ) :
    InLocalIntrinsicHolder B Ω θ α u ↔
      (∀ z ∈ Ω, DifferentiableAt ℝ (fun τ : ℝ ↦ u (expYB B τ z)) 0) ∧
        InLocalIntrinsicHolder B Ω θ (α - θ) (YBDeriv B u) ∧
        ∀ i : Fin d, InLocalZHolder B Ω i α u := by
  rw [InLocalIntrinsicHolder]; simp [loc_mid_lt_conds hθ0 hθ hα1 hα2]

theorem localIntrinsicHolderSeminorm_eq_mid_lt (B : BlockDrift d)
    (Ω K : Set (KolmogorovGroup B.toCLM)) {θ α : ℝ} (hθ0 : 0 < θ) (hθ : θ < 1)
    (hα1 : θ < α) (hα2 : α ≤ 1) (u : KolmogorovGroup B.toCLM → ℝ) :
    localIntrinsicHolderSeminorm B Ω K θ α u =
      localIntrinsicHolderSeminorm B Ω K θ (α - θ) (YBDeriv B u) +
        ∑ i : Fin d, localZHolderSeminorm B Ω K i α u := by
  rw [localIntrinsicHolderSeminorm]; simp [loc_mid_lt_conds hθ0 hθ hα1 hα2]

theorem inLocalIntrinsicHolder_iff_mid_gt (B : BlockDrift d)
    (Ω : Set (KolmogorovGroup B.toCLM)) {θ α : ℝ} (hθ : 1 < θ) (hα1 : 1 < α)
    (hα2 : α ≤ θ) (u : KolmogorovGroup B.toCLM → ℝ) :
    InLocalIntrinsicHolder B Ω θ α u ↔
      InLocalYHolder B Ω θ α u ∧
        (∀ (i : Fin d), ∀ z ∈ Ω,
          DifferentiableAt ℝ (fun τ : ℝ ↦ u (expZB B (coordBasis i) τ z)) 0) ∧
        ∀ i : Fin d, InLocalIntrinsicHolder B Ω θ (α - 1) (ZBiDeriv B i u) := by
  rw [InLocalIntrinsicHolder]; simp [loc_mid_gt_conds hθ hα1 hα2]

theorem localIntrinsicHolderSeminorm_eq_mid_gt (B : BlockDrift d)
    (Ω K : Set (KolmogorovGroup B.toCLM)) {θ α : ℝ} (hθ : 1 < θ) (hα1 : 1 < α)
    (hα2 : α ≤ θ) (u : KolmogorovGroup B.toCLM → ℝ) :
    localIntrinsicHolderSeminorm B Ω K θ α u =
      localYHolderSeminorm B Ω K θ α u +
        ∑ i : Fin d, localIntrinsicHolderSeminorm B Ω K θ (α - 1) (ZBiDeriv B i u) := by
  rw [localIntrinsicHolderSeminorm]; simp [loc_mid_gt_conds hθ hα1 hα2]

theorem inLocalIntrinsicHolder_iff_gt_max (B : BlockDrift d)
    (Ω : Set (KolmogorovGroup B.toCLM)) {θ α : ℝ} (hθ : 0 < θ)
    (hα : max 1 θ < α) (u : KolmogorovGroup B.toCLM → ℝ) :
    InLocalIntrinsicHolder B Ω θ α u ↔
      (∀ z ∈ Ω, DifferentiableAt ℝ (fun τ : ℝ ↦ u (expYB B τ z)) 0) ∧
        InLocalIntrinsicHolder B Ω θ (α - θ) (YBDeriv B u) ∧
        (∀ (i : Fin d), ∀ z ∈ Ω,
          DifferentiableAt ℝ (fun τ : ℝ ↦ u (expZB B (coordBasis i) τ z)) 0) ∧
        ∀ i : Fin d, InLocalIntrinsicHolder B Ω θ (α - 1) (ZBiDeriv B i u) := by
  rw [InLocalIntrinsicHolder]; simp [loc_gt_max_conds hθ hα]

theorem localIntrinsicHolderSeminorm_eq_gt_max (B : BlockDrift d)
    (Ω K : Set (KolmogorovGroup B.toCLM)) {θ α : ℝ} (hθ : 0 < θ)
    (hα : max 1 θ < α) (u : KolmogorovGroup B.toCLM → ℝ) :
    localIntrinsicHolderSeminorm B Ω K θ α u =
      localIntrinsicHolderSeminorm B Ω K θ (α - θ) (YBDeriv B u) +
        ∑ i : Fin d, localIntrinsicHolderSeminorm B Ω K θ (α - 1) (ZBiDeriv B i u) := by
  rw [localIntrinsicHolderSeminorm]; simp [loc_gt_max_conds hθ hα]

private lemma loc_induction (B : BlockDrift d) (θ : ℝ) (hθ0 : 0 < θ)
    (P : ℝ → (KolmogorovGroup B.toCLM → ℝ) → Prop)
    (h_min : ∀ α u, 0 < α → α ≤ min 1 θ → P α u)
    (h_lt : ∀ α u, θ < 1 → θ < α → α ≤ 1 → P (α - θ) (YBDeriv B u) → P α u)
    (h_gt : ∀ α u, 1 < θ → 1 < α → α ≤ θ → (∀ i, P (α - 1) (ZBiDeriv B i u)) → P α u)
    (h_max : ∀ α u, max 1 θ < α → P (α - θ) (YBDeriv B u) →
      (∀ i, P (α - 1) (ZBiDeriv B i u)) → P α u) : ∀ α u, 0 < α → P α u := by
  suffices h : ∀ n α u, Nat.ceil (α / min 1 θ) ≤ n → 0 < α → P α u from fun α u ↦ h _ α u le_rfl
  intro n; induction n with
  | zero => intro α u hn hα; exact absurd (lt_of_lt_of_le (Nat.ceil_pos.mpr
      (div_pos hα (lt_min zero_lt_one hθ0))) hn) (Nat.lt_irrefl 0)
  | succ n ih =>
    intro α u hn hα
    have hstep : ∀ {c : ℝ}, Nat.ceil ((α - c) / min 1 θ) < Nat.ceil (α / min 1 θ) →
        Nat.ceil ((α - c) / min 1 θ) ≤ n := fun hc ↦ Nat.le_of_lt_succ (lt_of_lt_of_le hc hn)
    by_cases h1 : α ≤ min 1 θ; · exact h_min α u hα h1
    by_cases h2 : α ≤ max 1 θ
    · by_cases hθ : θ < 1
      · have hα1 : θ < α := lt_of_not_ge (min_eq_right hθ.le ▸ h1)
        exact h_lt α u hθ hα1 (max_eq_left hθ.le ▸ h2)
          (ih _ _ (hstep (dec_YB hθ0 hα1)) (sub_pos.mpr hα1))
      · have hθgt : 1 < θ := lt_of_le_of_ne (le_of_not_gt hθ)
          (by rintro rfl; simp at h1 h2; linarith)
        have hα1 : 1 < α := lt_of_not_ge (min_eq_left hθgt.le ▸ h1)
        exact h_gt α u hθgt hα1 (max_eq_right hθgt.le ▸ h2)
          fun i ↦ ih _ _ (hstep (dec_ZB hθ0 hα1)) (sub_pos.mpr hα1)
    · have hmax := lt_of_not_ge h2
      have hY := lt_of_le_of_lt (le_max_right 1 θ) hmax
      have hZ := lt_of_le_of_lt (le_max_left 1 θ) hmax
      exact h_max α u hmax (ih _ _ (hstep (dec_YB hθ0 hY)) (sub_pos.mpr hY))
        fun i ↦ ih _ _ (hstep (dec_ZB hθ0 hZ)) (sub_pos.mpr hZ)

theorem localIntrinsicHolderSeminorm_nonneg (B : BlockDrift d)
    (Ω K : Set (KolmogorovGroup B.toCLM)) (θ α : ℝ) (u : KolmogorovGroup B.toCLM → ℝ) :
    0 ≤ localIntrinsicHolderSeminorm B Ω K θ α u := by
  by_cases h : 0 < θ ∧ 0 < α
  · refine loc_induction B θ h.1 (fun a f ↦ 0 ≤ localIntrinsicHolderSeminorm B Ω K θ a f)
      (fun a f ha h1 ↦ (localIntrinsicHolderSeminorm_eq_le_min B Ω K h.1 ha h1 f).symm ▸
        add_nonneg (localYHolderSeminorm_nonneg _ _ _ _ _ _)
          (Finset.sum_nonneg fun i _ ↦ localZHolderSeminorm_nonneg _ _ _ _ _ _))
      (fun a f hθ ha1 ha2 ih ↦
        (localIntrinsicHolderSeminorm_eq_mid_lt B Ω K h.1 hθ ha1 ha2 f).symm ▸
          add_nonneg ih (Finset.sum_nonneg fun i _ ↦ localZHolderSeminorm_nonneg _ _ _ _ _ _))
      (fun a f hθ ha1 ha2 ih ↦ (localIntrinsicHolderSeminorm_eq_mid_gt B Ω K hθ ha1 ha2 f).symm ▸
        add_nonneg (localYHolderSeminorm_nonneg _ _ _ _ _ _) (Finset.sum_nonneg fun i _ ↦ ih i))
      (fun a f hmax ihY ihZ ↦ (localIntrinsicHolderSeminorm_eq_gt_max B Ω K h.1 hmax f).symm ▸
        add_nonneg ihY (Finset.sum_nonneg fun i _ ↦ ihZ i)) α u h.2
  · rw [localIntrinsicHolderSeminorm, dite_eq_right_iff.mpr fun hh ↦ False.elim (h hh)]

theorem inLocalIntrinsicHolder_pos {B : BlockDrift d} {Ω : Set (KolmogorovGroup B.toCLM)}
    {θ α : ℝ} {u : KolmogorovGroup B.toCLM → ℝ} (hu : InLocalIntrinsicHolder B Ω θ α u) :
    0 < θ ∧ 0 < α := by
  by_contra h
  rw [InLocalIntrinsicHolder, dite_eq_right_iff.mpr fun hh ↦ False.elim (h hh)] at hu; exact hu

theorem localInhomogeneousNorm_eq_le_min (B : BlockDrift d) (Ω K : Set (KolmogorovGroup B.toCLM))
    {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α) (h1 : α ≤ min 1 θ) (u : KolmogorovGroup B.toCLM → ℝ) :
    localInhomogeneousNorm B Ω K θ α u = sSup ((fun z ↦ |u z|) '' K) +
      (localYHolderSeminorm B Ω K θ α u + ∑ i : Fin d, localZHolderSeminorm B Ω K i α u) := by
  rw [localInhomogeneousNorm]; simp [hθ, hα, h1]

theorem localInhomogeneousNorm_eq_mid_lt (B : BlockDrift d) (Ω K : Set (KolmogorovGroup B.toCLM))
    {θ α : ℝ} (hθ0 : 0 < θ) (hθ : θ < 1) (hα1 : θ < α) (hα2 : α ≤ 1)
    (u : KolmogorovGroup B.toCLM → ℝ) : localInhomogeneousNorm B Ω K θ α u =
      sSup ((fun z ↦ |u z|) '' K) + (localInhomogeneousNorm B Ω K θ (α - θ) (YBDeriv B u) +
        ∑ i : Fin d, localZHolderSeminorm B Ω K i α u) := by
  rw [localInhomogeneousNorm]; simp [loc_mid_lt_conds hθ0 hθ hα1 hα2]

theorem localInhomogeneousNorm_eq_mid_gt (B : BlockDrift d) (Ω K : Set (KolmogorovGroup B.toCLM))
    {θ α : ℝ} (hθ : 1 < θ) (hα1 : 1 < α) (hα2 : α ≤ θ) (u : KolmogorovGroup B.toCLM → ℝ) :
    localInhomogeneousNorm B Ω K θ α u = sSup ((fun z ↦ |u z|) '' K) +
      (localYHolderSeminorm B Ω K θ α u +
        ∑ i : Fin d, localInhomogeneousNorm B Ω K θ (α - 1) (ZBiDeriv B i u)) := by
  rw [localInhomogeneousNorm]; simp [loc_mid_gt_conds hθ hα1 hα2]

theorem localInhomogeneousNorm_eq_gt_max (B : BlockDrift d) (Ω K : Set (KolmogorovGroup B.toCLM))
    {θ α : ℝ} (hθ : 0 < θ) (hα : max 1 θ < α) (u : KolmogorovGroup B.toCLM → ℝ) :
    localInhomogeneousNorm B Ω K θ α u = sSup ((fun z ↦ |u z|) '' K) +
      (localInhomogeneousNorm B Ω K θ (α - θ) (YBDeriv B u) +
        ∑ i : Fin d, localInhomogeneousNorm B Ω K θ (α - 1) (ZBiDeriv B i u)) := by
  rw [localInhomogeneousNorm]; simp [loc_gt_max_conds hθ hα]

theorem localInhomogeneousNorm_nonneg (B : BlockDrift d) (Ω K : Set (KolmogorovGroup B.toCLM))
    (θ α : ℝ) (u : KolmogorovGroup B.toCLM → ℝ) : 0 ≤ localInhomogeneousNorm B Ω K θ α u := by
  have hs : ∀ f : KolmogorovGroup B.toCLM → ℝ, 0 ≤ sSup ((fun z ↦ |f z|) '' K) := fun f ↦
    Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)
  have hy := localYHolderSeminorm_nonneg B Ω K; have hz := localZHolderSeminorm_nonneg B Ω K
  by_cases h : 0 < θ ∧ 0 < α
  · refine loc_induction B θ h.1 (fun a f ↦ 0 ≤ localInhomogeneousNorm B Ω K θ a f)
      (fun a f ha h1 ↦ (localInhomogeneousNorm_eq_le_min B Ω K h.1 ha h1 f).symm ▸
        add_nonneg (hs f) (add_nonneg (hy θ a f) (Finset.sum_nonneg fun i _ ↦ hz i a f)))
      (fun a f hθ ha1 ha2 ih ↦ (localInhomogeneousNorm_eq_mid_lt B Ω K h.1 hθ ha1 ha2 f).symm ▸
        add_nonneg (hs f) (add_nonneg ih (Finset.sum_nonneg fun i _ ↦ hz i a f)))
      (fun a f hθ ha1 ha2 ih ↦ (localInhomogeneousNorm_eq_mid_gt B Ω K hθ ha1 ha2 f).symm ▸
        add_nonneg (hs f) (add_nonneg (hy θ a f) (Finset.sum_nonneg fun i _ ↦ ih i)))
      (fun a f hmax ihY ihZ ↦ (localInhomogeneousNorm_eq_gt_max B Ω K h.1 hmax f).symm ▸
        add_nonneg (hs f) (add_nonneg ihY (Finset.sum_nonneg fun i _ ↦ ihZ i))) α u h.2
  · rw [localInhomogeneousNorm, dite_eq_right_iff.mpr fun hh ↦ False.elim (h hh)]

theorem localIntrinsicHolderSeminorm_le_localInhomogeneousNorm (B : BlockDrift d)
    (Ω K : Set (KolmogorovGroup B.toCLM)) (θ α : ℝ) (u : KolmogorovGroup B.toCLM → ℝ) :
    localIntrinsicHolderSeminorm B Ω K θ α u ≤ localInhomogeneousNorm B Ω K θ α u := by
  have hs : ∀ f : KolmogorovGroup B.toCLM → ℝ, 0 ≤ sSup ((fun z ↦ |f z|) '' K) := fun f ↦
    Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)
  by_cases h : 0 < θ ∧ 0 < α
  · refine loc_induction B θ h.1
      (fun a f ↦ localIntrinsicHolderSeminorm B Ω K θ a f ≤ localInhomogeneousNorm B Ω K θ a f)
      (fun a f ha h1 ↦ by
        rw [localIntrinsicHolderSeminorm_eq_le_min B Ω K h.1 ha h1,
          localInhomogeneousNorm_eq_le_min B Ω K h.1 ha h1]; exact le_add_of_nonneg_left (hs f))
      (fun a f hθ ha1 ha2 ih ↦ by
        rw [localIntrinsicHolderSeminorm_eq_mid_lt B Ω K h.1 hθ ha1 ha2,
          localInhomogeneousNorm_eq_mid_lt B Ω K h.1 hθ ha1 ha2]
        exact le_add_of_nonneg_of_le (hs f) (add_le_add_left ih _))
      (fun a f hθ ha1 ha2 ih ↦ by
        rw [localIntrinsicHolderSeminorm_eq_mid_gt B Ω K hθ ha1 ha2,
          localInhomogeneousNorm_eq_mid_gt B Ω K hθ ha1 ha2]
        exact le_add_of_nonneg_of_le (hs f)
          (add_le_add_right (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ ih i) _))
      (fun a f hmax ihY ihZ ↦ by
        rw [localIntrinsicHolderSeminorm_eq_gt_max B Ω K h.1 hmax,
          localInhomogeneousNorm_eq_gt_max B Ω K h.1 hmax]
        exact le_add_of_nonneg_of_le (hs f)
          (add_le_add ihY (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ ihZ i))) α u h.2
  · rw [localIntrinsicHolderSeminorm, localInhomogeneousNorm,
      dite_eq_right_iff.mpr fun hh ↦ False.elim (h hh),
      dite_eq_right_iff.mpr fun hh ↦ False.elim (h hh)]

theorem abs_le_localInhomogeneousNorm {B : BlockDrift d} {Ω K : Set (KolmogorovGroup B.toCLM)}
    (hK : IsCompact K) {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α)
    {u : KolmogorovGroup B.toCLM → ℝ} (hu : ContinuousOn u K)
    {z : KolmogorovGroup B.toCLM} (hz : z ∈ K) :
    |u z| ≤ localInhomogeneousNorm B Ω K θ α u := by
  have hle : |u z| ≤ sSup ((fun w ↦ |u w|) '' K) :=
    le_csSup (hK.bddAbove_image hu.norm) ⟨z, hz, rfl⟩
  rw [localInhomogeneousNorm]; simp only [hθ, hα, and_self, ↓reduceDIte]
  refine le_add_of_le_of_nonneg hle ?_
  have hY := localYHolderSeminorm_nonneg B Ω K θ α u
  have hZ := localZHolderSeminorm_nonneg B Ω K
  have hIY := localInhomogeneousNorm_nonneg B Ω K θ (α - θ) (YBDeriv B u)
  have hIZ := fun i ↦ localInhomogeneousNorm_nonneg B Ω K θ (α - 1) (ZBiDeriv B i u)
  split_ifs <;> exact add_nonneg (by first | exact hY | exact hIY)
    (Finset.sum_nonneg fun i _ ↦ by first | exact hZ i α u | exact hIZ i)

end LocalHolderSpaces

/-! ### 4. Base-Regime Local Spatial Hölder Estimate and Continuity (`0 < α ≤ min 1 θ`) -/

section LocalSpatialHolderAndContinuity

variable {d : ℕ}

private lemma tsum_pow_div_factorial_le_exp {x : ℝ} (hx : 0 ≤ x) :
    (∑' k : ℕ, x ^ k / (k.factorial : ℝ)) ≤ Real.exp x :=
  Real.tsum_le_of_sum_le (fun _ ↦ by positivity) fun s ↦
    (Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)))
      (fun _ _ _ ↦ by positivity)).trans (Real.sum_le_exp_of_nonneg hx _)

private lemma norm_wPrime_le {B : BlockDrift d} {θ τ : ℝ} (hθ : 0 < θ) (hτ0 : 0 ≤ τ)
    (hτ1 : τ ≤ 1) {w : VecSpace d} (hw : ‖w‖ = 1) : ‖wPrime B θ w τ‖ ≤ Real.exp ‖B.toCLM‖ := by
  have hsum : Summable (fun n : ℕ ↦ ‖B.toCLM‖ ^ (n + 2) / ((n + 2).factorial : ℝ)) :=
    (Real.summable_pow_div_factorial ‖B.toCLM‖).comp_injective fun _ _ h ↦ Nat.add_right_cancel h
  have hterm : ∀ n : ℕ, ‖(((-1 : ℝ) ^ n * τ ^ (θ * (n : ℝ))) / ((n + 2).factorial : ℝ)) •
      ((B.toCLM ^ (n + 2)) ((0 : VecSpace d), w))‖ ≤
      ‖B.toCLM‖ ^ (n + 2) / ((n + 2).factorial : ℝ) := fun n ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, Nat.abs_cast, abs_of_nonneg (Real.rpow_nonneg hτ0 _)]
    have hBp : ‖(B.toCLM ^ (n + 2)) ((0 : VecSpace d), w)‖ ≤ ‖B.toCLM‖ ^ (n + 2) := by
      have hw1 : ‖((0 : VecSpace d), w)‖ ≤ 1 := by
        simp only [Prod.norm_mk, norm_zero, hw, max_eq_right zero_le_one, le_rfl]
      exact ((B.toCLM ^ (n + 2)).le_opNorm _).trans
        (((mul_le_mul_of_nonneg_left hw1 (norm_nonneg _)).trans_eq (mul_one _)).trans
          (norm_pow_le' B.toCLM (by omega)))
    exact (mul_le_mul (div_le_div_of_nonneg_right (Real.rpow_le_one hτ0 hτ1 (by positivity))
      (by positivity)) hBp (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hsum_norm := Summable.of_norm_bounded hsum hterm
  rw [wPrime_def, remainderSeries_def]
  have htail_le :
      (∑' n : ℕ, ‖(((-1 : ℝ) ^ n * τ ^ (θ * (n : ℝ))) / ((n + 2).factorial : ℝ)) •
        ((B.toCLM ^ (n + 2)) ((0 : VecSpace d), w))‖) ≤
      ∑' n : ℕ, ‖B.toCLM‖ ^ (n + 2) / ((n + 2).factorial : ℝ) :=
    hsum_norm.norm.tsum_le_tsum hterm hsum
  refine (norm_snd_le _).trans ((norm_tsum_le_tsum_norm hsum_norm.norm).trans (htail_le.trans ?_))
  have hs := (Real.summable_pow_div_factorial ‖B.toCLM‖).sum_add_tsum_nat_add 2
  have hnn : 0 ≤ ∑ k ∈ Finset.range 2, ‖B.toCLM‖ ^ k / (k.factorial : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  linarith [tsum_pow_div_factorial_le_exp (norm_nonneg B.toCLM)]

private lemma norm_exp_smul_sub_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] (A : W →L[ℝ] W) {s : ℝ} (hs : |s| ≤ 1) (ξ : W) :
    ‖(NormedSpace.exp (s • A)) ξ - ξ‖ ≤ |s| * ‖A‖ * Real.exp ‖A‖ * ‖ξ‖ := by
  have hsum_op : Summable (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • ((s • A) ^ n)) := by
    refine Summable.of_norm_bounded_eventually_nat (Real.summable_pow_div_factorial ‖s • A‖)
      (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_pow_le' _ hn) (by positivity)
  have hsum_v : Summable (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • (((s • A) ^ n) ξ)) :=
    (ContinuousLinearMap.apply ℝ W ξ).summable hsum_op
  have hexp : (NormedSpace.exp (s • A)) ξ = ∑' n : ℕ, (n.factorial : ℝ)⁻¹ • (((s • A) ^ n) ξ) := by
    rw [congrFun (NormedSpace.exp_eq_tsum ℝ) (s • A)]
    exact (ContinuousLinearMap.apply ℝ W ξ).map_tsum hsum_op
  have hsplit := hsum_v.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one] at hsplit; rw [hexp, ← hsplit, show ((0 : ℕ).factorial : ℝ)⁻¹ •
    (((s • A) ^ 0) ξ) = ξ by simp, add_sub_cancel_left]
  have hg : Summable (fun n : ℕ ↦ (|s| * ‖A‖ * ‖ξ‖) * (‖A‖ ^ n / (n.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial ‖A‖).mul_left _
  have hterm : ∀ n : ℕ, ‖((n + 1).factorial : ℝ)⁻¹ • (((s • A) ^ (n + 1)) ξ)‖ ≤
      (|s| * ‖A‖ * ‖ξ‖) * (‖A‖ ^ n / (n.factorial : ℝ)) := fun n ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast, smul_pow,
      smul_apply, norm_smul, Real.norm_eq_abs, abs_pow]
    have hsp : |s| ^ (n + 1) ≤ |s| := by
      rw [pow_succ]; exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg s) hs)
    have hBp : ‖(A ^ (n + 1)) ξ‖ ≤ ‖A‖ * ‖A‖ ^ n * ‖ξ‖ :=
      ((A ^ (n + 1)).le_opNorm ξ).trans
        (mul_le_mul_of_nonneg_right ((norm_pow_le' A (by omega)).trans_eq (pow_succ' _ _))
          (norm_nonneg _))
    have hinv : (((n + 1).factorial : ℝ))⁻¹ ≤ ((n.factorial : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) (Nat.cast_le.mpr (Nat.factorial_le (by omega)))
    exact (mul_le_mul hinv (mul_le_mul hsp hBp (norm_nonneg _) (by positivity))
      (by positivity) (by positivity)).trans_eq (by ring)
  refine (tsum_of_norm_bounded hg.hasSum hterm).trans ?_
  rw [tsum_mul_left]; exact (mul_le_mul_of_nonneg_left (tsum_pow_div_factorial_le_exp
    (norm_nonneg A)) (by positivity)).trans_eq (by ring)

private lemma norm_partial_coord_le (v : VecSpace d) (k : ℕ) :
    ‖∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k), (v.ofLp i) • coordBasis i‖ ≤ ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, coordBasis_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  split_ifs <;> simp [sq_nonneg]

private lemma abs_expZB_vec_sub_le {B : BlockDrift d} {Ω K : Set (KolmogorovGroup B.toCLM)}
    (hK : IsCompact K) (hKne : K.Nonempty) (hKΩ : K ⊆ Ω) {a : ℝ} (ha0 : 0 < a)
    {u : KolmogorovGroup B.toCLM → ℝ} (hu : ∀ i : Fin d, InLocalZHolder B Ω i a u)
    {z : KolmogorovGroup B.toCLM} {v : VecSpace d} {s : ℝ}
    (hmem : ∀ k ≤ d, (⟨z.t, (z.ξ.1, z.ξ.2 + s • ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦
      i.val < k), (v.ofLp i) • coordBasis i)⟩ : KolmogorovGroup B.toCLM) ∈ K)
    (hs : |s| * ‖v‖ < domainExitRadius B Ω K) :
    |u (expZB B v s z) - u z| ≤
      (∑ i : Fin d, localZHolderSeminorm B Ω K i a u) * (|s| * ‖v‖) ^ a := by
  let q : ℕ → KolmogorovGroup B.toCLM := fun k ↦
    ⟨z.t, (z.ξ.1, z.ξ.2 + s • ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k),
      (v.ofLp i) • coordBasis i)⟩
  have hfilt_d : Finset.univ.filter (fun i : Fin d ↦ i.val < d) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ ↦ i.isLt
  have hqd : q d = expZB B v s z := by
    have hv_sum : ∑ i : Fin d, (v.ofLp i) • coordBasis i = v := by
      ext j; simp [Finset.sum_apply, coordBasis_apply]
    ext <;> simp [q, hv_sum]
  have htel : ∀ m ≤ d, |u (q m) - u z| ≤
      (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < m),
        localZHolderSeminorm B Ω K i a u) * (|s| * ‖v‖) ^ a := by
    intro m hm; induction m with
    | zero =>
      have h0 : q 0 = z := by ext <;> simp [q]
      simp [h0]
    | succ m ih =>
      have hmd : m < d := Nat.lt_of_succ_le hm
      have hfilt : Finset.univ.filter (fun i : Fin d ↦ i.val < m + 1) =
          insert ⟨m, hmd⟩ (Finset.univ.filter (fun i : Fin d ↦ i.val < m)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnot : (⟨m, hmd⟩ : Fin d) ∉ Finset.univ.filter (fun i : Fin d ↦ i.val < m) := by simp
      have hstep : q (m + 1) = expZB B (coordBasis ⟨m, hmd⟩) (s * v.ofLp ⟨m, hmd⟩) (q m) := by
        ext
        · simp [q]
        · simp [q]
        · simp only [q, expZB_ξ, hfilt, Finset.sum_insert hnot, smul_add, smul_smul]
          abel_nf
      have hvi : |s * v.ofLp ⟨m, hmd⟩| ≤ |s| * ‖v‖ := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v _) (abs_nonneg s)
      have hsingle := abs_expZB_sub_le_localZHolderSeminorm hK hKne hKΩ ha0 (hu ⟨m, hmd⟩)
        (hmem m hmd.le) (lt_of_le_of_lt hvi hs)
      rw [← hstep] at hsingle
      change |u (q (m + 1)) - u (q m)| ≤ _ at hsingle
      have hpow := Real.rpow_le_rpow (abs_nonneg _) hvi ha0.le
      have htri : |u (q (m + 1)) - u z| ≤ |u (q (m + 1)) - u (q m)| + |u (q m) - u z| := by
        simpa [sub_add_sub_cancel] using abs_add_le (u (q (m + 1)) - u (q m)) (u (q m) - u z)
      have hpow_nn : 0 ≤ (|s| * ‖v‖) ^ a := Real.rpow_nonneg (by positivity) a
      have ihm := ih hmd.le
      rw [hfilt, Finset.sum_insert hnot, add_mul]
      nlinarith [localZHolderSeminorm_nonneg B Ω K ⟨m, hmd⟩ a u]
  have hfin := htel d le_rfl; rwa [hqd, hfilt_d] at hfin

private lemma exists_compact_thickening {B : BlockDrift d}
    {Ω K : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) (hK : IsCompact K)
    (hKne : K.Nonempty) (hKΩ : K ⊆ Ω) :
    ∃ (K₁ : Set (KolmogorovGroup B.toCLM)) (ρ : ℝ), 0 < ρ ∧ IsCompact K₁ ∧ K₁.Nonempty ∧
      K ⊆ K₁ ∧ K₁ ⊆ Ω ∧
      ∀ z ∈ K, ∀ q : KolmogorovGroup B.toCLM, dist (z.t, z.ξ) (q.t, q.ξ) ≤ ρ → q ∈ K₁ := by
  let e := homeomorphProdKolmogorovGroup B.toCLM
  have hKc : IsCompact (e '' K) := hK.image e.continuous
  obtain ⟨ρ, hρ, hsub⟩ := hKc.exists_cthickening_subset_open (e.isOpenMap Ω hΩ) (Set.image_mono hKΩ)
  obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall (0 : ℝ × (VecSpace d × VecSpace d))
  have hR0 : 0 ≤ R := (dist_nonneg (x := e hKne.some) (y := 0)).trans
    (Metric.mem_closedBall.mp (hR ⟨hKne.some, hKne.some_mem, rfl⟩))
  have hct_sub : Metric.cthickening ρ (e '' K) ⊆ Metric.closedBall 0 (R + ρ) := by
    intro p hp; rw [Metric.mem_cthickening_iff] at hp; rw [Metric.mem_closedBall]
    by_contra hlt; push Not at hlt
    let δ_ex : ℝ := dist p 0 - (R + ρ)
    have hδ_ex : 0 < δ_ex := sub_pos.mpr hlt
    have hlow1 : ENNReal.ofReal ρ < ENNReal.ofReal (ρ + δ_ex) :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    have hlow2 : ENNReal.ofReal (ρ + δ_ex) ≤ Metric.infEDist p (e '' K) :=
      Metric.le_infEDist.mpr fun y hy ↦ by
        have hyR := Metric.mem_closedBall.mp (hR hy); have htri := dist_triangle p y 0
        rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (by dsimp [δ_ex]; linarith)
    exact not_le.mpr (lt_of_lt_of_le hlow1 hlow2) hp
  refine ⟨e.symm '' Metric.cthickening ρ (e '' K), ρ, hρ,
    ((isCompact_closedBall 0 (R + ρ)).of_isClosed_subset Metric.isClosed_cthickening hct_sub).image
      e.symm.continuous,
    ⟨e.symm (e hKne.some), ⟨e hKne.some, Metric.self_subset_cthickening _ ⟨_, hKne.some_mem, rfl⟩,
      rfl⟩⟩,
    fun z hz ↦ ⟨e z, Metric.self_subset_cthickening _ ⟨z, hz, rfl⟩, e.symm_apply_apply z⟩,
    fun q ⟨p, hp, hpq⟩ ↦ by
      obtain ⟨z, hzΩ, hzp⟩ := hsub hp; rw [← hpq, ← hzp, e.symm_apply_apply]; exact hzΩ,
    fun z hz q hd ↦ ⟨(q.t, q.ξ), ?_, rfl⟩⟩
  rw [Metric.mem_cthickening_iff]
  refine (iInf₂_le (z.t, z.ξ) (⟨z, hz, rfl⟩ : (z.t, z.ξ) ∈ e '' K)).trans ?_
  rw [edist_dist, dist_comm]; exact ENNReal.ofReal_le_ofReal hd

private lemma trajZ₂_eq (B : BlockDrift d) (w : VecSpace d) (τ : ℝ)
    (z : KolmogorovGroup B.toCLM) : trajZ₂ B w τ z = expZB B w τ z := rfl

private lemma trajZ₃_eq (B : BlockDrift d) (θ : ℝ) (w : VecSpace d) (τ : ℝ)
    (z : KolmogorovGroup B.toCLM) : trajZ₃ B θ w τ z = expYB B (τ ^ θ) (trajZ₂ B w τ z) := rfl

private lemma trajZ₄_eq (B : BlockDrift d) (θ : ℝ) (w : VecSpace d) (τ : ℝ)
    (z : KolmogorovGroup B.toCLM) : trajZ₄ B θ w τ z = expZB B w (-τ) (trajZ₃ B θ w τ z) := rfl

private lemma trajZ₅_eq (B : BlockDrift d) (θ : ℝ) (w : VecSpace d) (τ : ℝ)
    (z : KolmogorovGroup B.toCLM) :
    trajZ₅ B θ w τ z = expYB B (-(τ ^ θ)) (trajZ₄ B θ w τ z) := rfl

private lemma trajZ₆_eq (B : BlockDrift d) (θ : ℝ) (w : VecSpace d) (τ : ℝ)
    (z : KolmogorovGroup B.toCLM) :
    trajZ₆ B θ w τ z = expZB B (B.B₂₂ w) (-(τ ^ (θ + 1))) (trajZ₅ B θ w τ z) := rfl

private lemma connectMap_step_bounds {B : BlockDrift d}
    {Ω K K₁ : Set (KolmogorovGroup B.toCLM)} {ρ δ₁ R_K : ℝ} (hρ : 0 < ρ) (hδ₁ : 0 < δ₁)
    (hK₁Ω : K₁ ⊆ Ω)
    (hthick : ∀ z ∈ K, ∀ q : KolmogorovGroup B.toCLM, dist (z.t, z.ξ) (q.t, q.ξ) ≤ ρ → q ∈ K₁)
    (hξ_bdd : ∀ z ∈ K, ‖z.ξ‖ ≤ R_K) (hR : 0 < R_K) {θ : ℝ} (hθ : 0 < θ)
    {w : VecSpace d} (hw : ‖w‖ = 1) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hτθ_r : τ ^ θ ≤ min (ρ / (2 * (‖B.toCLM‖ * Real.exp ‖B.toCLM‖ * (R_K + 1) + 1))) (δ₁ / 2))
    (hτW_r : τ * (2 + 2 * ‖B.B₂₂‖ + 2 * Real.exp ‖B.toCLM‖) ≤ min (ρ / 4) (δ₁ / 2))
    {h : VecSpace d} (hh_ρ4 : ‖h‖ ≤ ρ / 4) {z : KolmogorovGroup B.toCLM} (hz : z ∈ K)
    (hmap : connectMap B θ w τ z = ⟨z.t, (z.ξ.1 + h, z.ξ.2)⟩) :
    (⟨z.t, (z.ξ.1 + h, z.ξ.2)⟩ : KolmogorovGroup B.toCLM) ∈ Ω ∧
    trajZ₂ B w τ z ∈ K₁ ∧ trajZ₅ B θ w τ z ∈ K₁ ∧
    trajZ₄ B θ w τ z = expYB B (τ ^ θ) (trajZ₅ B θ w τ z) ∧
    τ ^ θ < δ₁ ∧ τ * ‖w‖ < δ₁ ∧ τ ^ (θ + 1) * ‖B.B₂₂ w‖ < δ₁ ∧
    τ ^ (2 * θ + 1) * ‖wPrime B θ w τ‖ < δ₁ ∧
    (∀ k ≤ d, (⟨z.t, (z.ξ.1, z.ξ.2 + τ • ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k),
      (w.ofLp i) • coordBasis i)⟩ : KolmogorovGroup B.toCLM) ∈ K₁) ∧
    (∀ k ≤ d, (⟨(trajZ₃ B θ w τ z).t, ((trajZ₃ B θ w τ z).ξ.1, (trajZ₃ B θ w τ z).ξ.2 +
      (-τ) • ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k),
        (w.ofLp i) • coordBasis i)⟩ : KolmogorovGroup B.toCLM) ∈ K₁) ∧
    (∀ k ≤ d, (⟨(trajZ₅ B θ w τ z).t, ((trajZ₅ B θ w τ z).ξ.1, (trajZ₅ B θ w τ z).ξ.2 +
      (-(τ ^ (θ + 1))) • ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k),
        ((B.B₂₂ w).ofLp i) • coordBasis i)⟩ : KolmogorovGroup B.toCLM) ∈ K₁) ∧
    (∀ k ≤ d, (⟨(trajZ₆ B θ w τ z).t, ((trajZ₆ B θ w τ z).ξ.1, (trajZ₆ B θ w τ z).ξ.2 +
      (τ ^ (2 * θ + 1)) • ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k),
        ((wPrime B θ w τ).ofLp i) • coordBasis i)⟩ : KolmogorovGroup B.toCLM) ∈ K₁) := by
  let M_exp : ℝ := ‖B.toCLM‖ * Real.exp ‖B.toCLM‖ * (R_K + 1) + 1
  let W_max : ℝ := 2 + 2 * ‖B.B₂₂‖ + 2 * Real.exp ‖B.toCLM‖
  have hτθ0 : 0 ≤ τ ^ θ := Real.rpow_nonneg hτ0 θ
  have haτθ : |τ ^ θ| = τ ^ θ := abs_of_nonneg hτθ0
  have hMexp1 : 1 ≤ M_exp := by
    dsimp [M_exp]
    linarith [mul_nonneg (mul_nonneg (norm_nonneg B.toCLM) (Real.exp_nonneg ‖B.toCLM‖))
      (by linarith : 0 ≤ R_K + 1)]
  have hMexp_pos : 0 < 2 * M_exp := by linarith
  have hτθ_ρ : τ ^ θ ≤ ρ := (hτθ_r.trans (min_le_left _ _)).trans
    ((div_le_iff₀ hMexp_pos).mpr (by nlinarith))
  have hτθ_δ₁ : τ ^ θ < δ₁ := lt_of_le_of_lt (hτθ_r.trans (min_le_right _ _)) (half_lt_self hδ₁)
  have hτ_ρ : τ * W_max ≤ ρ / 4 := hτW_r.trans (min_le_left _ _)
  have hτ_δ₁ : τ * W_max < δ₁ := lt_of_le_of_lt (hτW_r.trans (min_le_right _ _)) (half_lt_self hδ₁)
  have h1W : (1 : ℝ) ≤ W_max := by
    dsimp [W_max]; linarith [norm_nonneg B.B₂₂, Real.exp_pos ‖B.toCLM‖]
  have hsub_mem : ∀ (q : KolmogorovGroup B.toCLM) (v : VecSpace d) (s : ℝ),
      |q.t - z.t| ≤ τ ^ θ → ‖q.ξ - z.ξ‖ + |s| * ‖v‖ ≤ ρ →
      ∀ k ≤ d, (⟨q.t, (q.ξ.1, q.ξ.2 + s • ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k),
        (v.ofLp i) • coordBasis i)⟩ : KolmogorovGroup B.toCLM) ∈ K₁ := by
    intro q v s hqt hqξ k _; refine hthick z hz _ ?_
    rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm, max_le_iff]
    refine ⟨abs_sub_comm z.t q.t ▸ hqt.trans hτθ_ρ, ?_⟩
    let vk := ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k), (v.ofLp i) • coordBasis i
    have hdiff : ((q.ξ.1, q.ξ.2 + s • vk) : VecSpace d × VecSpace d) - z.ξ =
        (q.ξ - z.ξ) + ((0 : VecSpace d), s • vk) := by ext <;> simp; ring
    rw [norm_sub_rev]
    change ‖((q.ξ.1, q.ξ.2 + s • vk) : VecSpace d × VecSpace d) - z.ξ‖ ≤ ρ
    rw [hdiff]; calc ‖(q.ξ - z.ξ) + ((0 : VecSpace d), s • vk)‖
      _ ≤ ‖q.ξ - z.ξ‖ + ‖((0 : VecSpace d), s • vk)‖ := norm_add_le _ _
      _ = ‖q.ξ - z.ξ‖ + |s| * ‖vk‖ := by
          congr 1
          rw [Prod.norm_mk, norm_zero, norm_smul, Real.norm_eq_abs, max_eq_right (by positivity)]
      _ ≤ ‖q.ξ - z.ξ‖ + |s| * ‖v‖ :=
          add_le_add_right (mul_le_mul_of_nonneg_left (norm_partial_coord_le v k) (abs_nonneg s)) _
      _ ≤ ρ := hqξ
  have hw_b : τ * ‖w‖ ≤ τ * W_max := by rw [hw, mul_one]; nlinarith
  have hm1 := hsub_mem z w τ (by simp [hτθ0]) (by simp [abs_of_nonneg hτ0]; linarith [hw_b, hτ_ρ])
  have hz₂_mem : trajZ₂ B w τ z ∈ K₁ := by
    have hfilt_d : Finset.univ.filter (fun i : Fin d ↦ i.val < d) = Finset.univ :=
      Finset.filter_true_of_mem fun i _ ↦ i.isLt
    have hv_sum : ∑ i : Fin d, (w.ofLp i) • coordBasis i = w := by
      ext j; simp [Finset.sum_apply, coordBasis_apply]
    have heq : (⟨z.t, (z.ξ.1, z.ξ.2 + τ • ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < d),
        (w.ofLp i) • coordBasis i)⟩ : KolmogorovGroup B.toCLM) = trajZ₂ B w τ z := by
      ext <;> simp [trajZ₂_eq, hv_sum]
    rw [← heq]; exact hm1 d le_rfl
  have hz₃_ξ_dist : ‖(trajZ₃ B θ w τ z).ξ - z.ξ‖ ≤ ρ / 2 + τ := by
    have h32 : (trajZ₃ B θ w τ z).ξ - z.ξ =
        ((NormedSpace.exp ((τ ^ θ) • B.toCLM)) (trajZ₂ B w τ z).ξ - (trajZ₂ B w τ z).ξ) +
          ((0 : VecSpace d), τ • w) := by
      ext <;> simp [trajZ₃_eq, trajZ₂_eq, sub_eq_add_neg, add_assoc]
    have hz₂_norm : ‖(trajZ₂ B w τ z).ξ‖ ≤ R_K + 1 := by
      have hsp : (trajZ₂ B w τ z).ξ = z.ξ + ((0 : VecSpace d), τ • w) := by
        ext <;> simp [trajZ₂_eq]
      have h1 : ‖(trajZ₂ B w τ z).ξ‖ ≤ ‖z.ξ‖ + τ := by
        rw [hsp]; exact (norm_add_le _ _).trans (by
          simp only [Prod.norm_mk, norm_zero, norm_smul, Real.norm_of_nonneg hτ0, hw, mul_one,
            max_eq_right hτ0]; exact le_rfl)
      linarith [hξ_bdd z hz]
    have hexp := norm_exp_smul_sub_le B.toCLM
      (by rw [haτθ]; exact Real.rpow_le_one hτ0 hτ1 hθ.le) (trajZ₂ B w τ z).ξ
    rw [haτθ] at hexp
    have hexp_ρ : τ ^ θ * ‖B.toCLM‖ * Real.exp ‖B.toCLM‖ * ‖(trajZ₂ B w τ z).ξ‖ ≤ ρ / 2 := by
      have h2 : τ ^ θ * (‖B.toCLM‖ * Real.exp ‖B.toCLM‖ * (R_K + 1)) ≤
          (ρ / (2 * M_exp)) * M_exp := by
        refine mul_le_mul (hτθ_r.trans (min_le_left _ _)) ?_ (by positivity) (by positivity)
        dsimp [M_exp]; linarith [mul_nonneg (mul_nonneg (norm_nonneg B.toCLM)
          (Real.exp_nonneg ‖B.toCLM‖)) (by linarith : 0 ≤ R_K + 1)]
      have h3 : (ρ / (2 * M_exp)) * M_exp = ρ / 2 := by
        field_simp [show M_exp ≠ 0 by dsimp [M_exp]; positivity]
      nlinarith [mul_nonneg hτθ0 (mul_nonneg (norm_nonneg B.toCLM) (Real.exp_nonneg ‖B.toCLM‖))]
    rw [h32]; exact (norm_add_le _ _).trans (by
      simp only [Prod.norm_mk, norm_zero, norm_smul, Real.norm_of_nonneg hτ0, hw, mul_one,
        max_eq_right hτ0]; linarith)
  have hm2 := hsub_mem (trajZ₃ B θ w τ z) w (-τ) (by simp [trajZ₃_eq, trajZ₂_eq, haτθ])
    (by rw [abs_neg, abs_of_nonneg hτ0]
        calc ‖(trajZ₃ B θ w τ z).ξ - z.ξ‖ + τ * ‖w‖
          _ ≤ (ρ / 2 + τ) + τ * W_max := add_le_add hz₃_ξ_dist hw_b
          _ ≤ (ρ / 2 + ρ / 4) + ρ / 4 := add_le_add (add_le_add_right
              ((le_mul_of_one_le_right hτ0 h1W).trans hτ_ρ) (ρ / 2)) hτ_ρ
          _ = ρ := by ring)
  have hz₆_coord : trajZ₆ B θ w τ z =
      ⟨z.t, (z.ξ.1 + h, z.ξ.2 - (τ ^ (2 * θ + 1)) • wPrime B θ w τ)⟩ := by
    have hc := hmap; rw [connectMap_def, expZB_def] at hc
    have hct := congrArg (fun q : KolmogorovGroup B.toCLM ↦ q.t) hc
    have hcx := congrArg (fun q : KolmogorovGroup B.toCLM ↦ q.ξ.1) hc
    have hcv := congrArg (fun q : KolmogorovGroup B.toCLM ↦ q.ξ.2) hc
    exact KolmogorovGroup.ext hct (Prod.ext hcx (eq_sub_of_add_eq hcv))
  have hz₅_coord : trajZ₅ B θ w τ z =
      ⟨z.t, (z.ξ.1 + h, z.ξ.2 - (τ ^ (2 * θ + 1)) • wPrime B θ w τ +
        (τ ^ (θ + 1)) • (B.B₂₂ w))⟩ := by
    have h6 := hz₆_coord; rw [trajZ₆_eq, expZB_def] at h6
    have h5t := congrArg (fun q : KolmogorovGroup B.toCLM ↦ q.t) h6
    have h5x := congrArg (fun q : KolmogorovGroup B.toCLM ↦ q.ξ.1) h6
    have h5v := congrArg (fun q : KolmogorovGroup B.toCLM ↦ q.ξ.2) h6
    have h5v' := eq_sub_of_add_eq h5v
    rw [neg_smul, sub_neg_eq_add] at h5v'
    exact KolmogorovGroup.ext h5t (Prod.ext h5x h5v')
  have hp_le_τ : ∀ {p : ℝ}, 1 ≤ p → τ ^ p ≤ τ := fun hp ↦
    (Real.rpow_le_rpow_of_exponent_ge' hτ0 hτ1 zero_le_one hp).trans_eq (Real.rpow_one τ)
  have hw'_le : τ ^ (2 * θ + 1) * ‖wPrime B θ w τ‖ ≤ τ * Real.exp ‖B.toCLM‖ :=
    mul_le_mul (hp_le_τ (by linarith)) (norm_wPrime_le hθ hτ0 hτ1 hw) (norm_nonneg _) hτ0
  have hB22_le : τ ^ (θ + 1) * ‖B.B₂₂ w‖ ≤ τ * ‖B.B₂₂‖ :=
    mul_le_mul (hp_le_τ (by linarith)) ((B.B₂₂.le_opNorm w).trans_eq (by rw [hw, mul_one]))
      (norm_nonneg _) hτ0
  have hz₅_ξ_dist : ‖(trajZ₅ B θ w τ z).ξ - z.ξ‖ ≤ ρ / 4 + τ * (‖B.B₂₂‖ + Real.exp ‖B.toCLM‖) := by
    have hdiff : (trajZ₅ B θ w τ z).ξ - z.ξ =
        (h, -((τ ^ (2 * θ + 1)) • wPrime B θ w τ) + (τ ^ (θ + 1)) • (B.B₂₂ w)) := by
      rw [hz₅_coord]; ext <;> simp [sub_eq_add_neg]; ring
    rw [hdiff]
    have h2 : ‖-((τ ^ (2 * θ + 1)) • wPrime B θ w τ) + (τ ^ (θ + 1)) • (B.B₂₂ w)‖ ≤
        τ * (‖B.B₂₂‖ + Real.exp ‖B.toCLM‖) :=
      (norm_add_le _ _).trans (by
        rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hτ0 _),
          Real.norm_of_nonneg (Real.rpow_nonneg hτ0 _)]; linarith)
    exact (Prod.norm_mk _ _).le.trans (max_le
      (by linarith [show 0 ≤ τ * (‖B.B₂₂‖ + Real.exp ‖B.toCLM‖) by positivity])
      (by linarith [norm_nonneg h]))
  have hz₅_mem : trajZ₅ B θ w τ z ∈ K₁ := by
    refine hthick z hz _ ?_
    rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm, hz₅_coord, sub_self, abs_zero, max_le_iff]
    refine ⟨hρ.le, ?_⟩
    have hle : τ * (‖B.B₂₂‖ + Real.exp ‖B.toCLM‖) ≤ τ * W_max :=
      mul_le_mul_of_nonneg_left
        (by dsimp [W_max]; linarith [norm_nonneg B.B₂₂, Real.exp_pos ‖B.toCLM‖]) hτ0
    have h5d := hz₅_ξ_dist; rw [hz₅_coord] at h5d
    calc ‖z.ξ - (z.ξ.1 + h, z.ξ.2 - τ ^ (2 * θ + 1) • wPrime B θ w τ + τ ^ (θ + 1) • B.B₂₂ w)‖
      _ = ‖(z.ξ.1 + h, z.ξ.2 - τ ^ (2 * θ + 1) • wPrime B θ w τ + τ ^ (θ + 1) • B.B₂₂ w) - z.ξ‖ :=
          norm_sub_rev _ _
      _ ≤ ρ / 4 + τ * (‖B.B₂₂‖ + Real.exp ‖B.toCLM‖) := h5d
      _ ≤ ρ / 4 + ρ / 4 := add_le_add_right (hle.trans hτ_ρ) _
      _ ≤ ρ := by linarith
  have hm3 := hsub_mem (trajZ₅ B θ w τ z) (B.B₂₂ w) (-(τ ^ (θ + 1)))
    (by rw [hz₅_coord, sub_self, abs_zero]; exact hτθ0)
    (by rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg hτ0 _)]
        have : τ * (‖B.B₂₂‖ + Real.exp ‖B.toCLM‖) + τ * ‖B.B₂₂‖ ≤ τ * W_max := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left
            (by dsimp [W_max]; linarith [norm_nonneg B.B₂₂, Real.exp_pos ‖B.toCLM‖]) hτ0
        linarith [hz₅_ξ_dist, hτ_ρ])
  have hm4 := hsub_mem (trajZ₆ B θ w τ z) (wPrime B θ w τ) (τ ^ (2 * θ + 1))
    (by rw [hz₆_coord, sub_self, abs_zero]; exact hτθ0)
    (by rw [abs_of_nonneg (Real.rpow_nonneg hτ0 _)]
        have h6d : ‖(trajZ₆ B θ w τ z).ξ - z.ξ‖ ≤ ρ / 4 + τ * Real.exp ‖B.toCLM‖ := by
          have hdiff : (trajZ₆ B θ w τ z).ξ - z.ξ =
              (h, -((τ ^ (2 * θ + 1)) • wPrime B θ w τ)) := by
            rw [hz₆_coord]; ext <;> simp [sub_eq_add_neg]
          rw [hdiff]; exact (Prod.norm_mk _ _).le.trans (max_le
            (by linarith [show 0 ≤ τ * Real.exp ‖B.toCLM‖ by positivity])
            (by rw [norm_neg, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hτ0 _)]
                linarith [norm_nonneg h]))
        have : τ * Real.exp ‖B.toCLM‖ + τ * Real.exp ‖B.toCLM‖ ≤ τ * W_max := by
          dsimp [W_max]; nlinarith [norm_nonneg B.B₂₂]
        linarith [hτ_ρ])
  refine ⟨hK₁Ω (hthick z hz _ ?_), hz₂_mem, hz₅_mem,
    by rw [trajZ₅_eq, ← expYB_add, neg_add_cancel, expYB_zero], hτθ_δ₁,
    lt_of_le_of_lt hw_b hτ_δ₁,
    lt_of_le_of_lt (hB22_le.trans (mul_le_mul_of_nonneg_left
      (by dsimp [W_max]; linarith [Real.exp_pos ‖B.toCLM‖]) hτ0)) hτ_δ₁,
    lt_of_le_of_lt (hw'_le.trans (mul_le_mul_of_nonneg_left
      (by dsimp [W_max]; linarith [norm_nonneg B.B₂₂]) hτ0)) hτ_δ₁,
    hm1, hm2, hm3, hm4⟩
  rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm, sub_self, abs_zero, max_le_iff]
  have hξd : ((z.ξ.1 + h, z.ξ.2) : VecSpace d × VecSpace d) - z.ξ = (h, 0) := by ext <;> simp
  rw [norm_sub_rev, hξd, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
  exact ⟨hρ.le, by linarith⟩

/-- Local spatial Hölder bound in the base regime $0 < \alpha \le \min(1, \vartheta)$ via
Lemma `17` (`exists_connectMap_eq`). -/
theorem local_holder_x_le_min {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω K : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) (hK : IsCompact K)
    (hKne : K.Nonempty) (hKΩ : K ⊆ Ω) {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α)
    (hmin : α ≤ min 1 θ) {u : KolmogorovGroup B.toCLM → ℝ}
    (hu : InLocalIntrinsicHolder B Ω θ α u) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ z ∈ K, ∀ h : VecSpace d, ‖h‖ ≤ δ →
      (⟨z.t, (z.ξ.1 + h, z.ξ.2)⟩ : KolmogorovGroup B.toCLM) ∈ Ω ∧
        |u ⟨z.t, (z.ξ.1 + h, z.ξ.2)⟩ - u z| ≤ C * ‖h‖ ^ (α / (θ + 1)) := by
  by_cases hd0 : d = 0
  · subst hd0; refine ⟨1, zero_lt_one, 0, le_rfl, fun z hz h _ ↦ ?_⟩
    rw [Subsingleton.elim h 0]
    simp [hKΩ hz, Real.zero_rpow (div_pos hα (by linarith : 0 < θ + 1)).ne']
  have : NeZero d := ⟨hd0⟩
  obtain ⟨huY, huZ⟩ := (inLocalIntrinsicHolder_iff_le_min B Ω hθ hα hmin u).mp hu
  obtain ⟨K₁, ρ, hρ, hK₁, hK₁ne, _, hK₁Ω, hthick⟩ := exists_compact_thickening hΩ hK hKne hKΩ
  let δ₁ := domainExitRadius B Ω K₁
  have hδ₁ : 0 < δ₁ := domainExitRadius_pos hΩ hK₁ hK₁ne hK₁Ω
  obtain ⟨εc, hεc, hconn⟩ := exists_connectMap_eq B hB hθ
  have hξ_bdd := hK.bddAbove_image (continuous_kolmogorovGroup_ξ B.toCLM).continuousOn.norm
  let R_K : ℝ := sSup ((fun z : KolmogorovGroup B.toCLM ↦ ‖z.ξ‖) '' K) + 1
  have hR_pos : 0 < R_K := by
    have := Real.sSup_nonneg (s := (fun z : KolmogorovGroup B.toCLM ↦ ‖z.ξ‖) '' K)
      (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _); linarith
  let M_exp : ℝ := ‖B.toCLM‖ * Real.exp ‖B.toCLM‖ * (R_K + 1) + 1
  let C_B : ℝ := 2 * ‖B.invB₁₂ hB‖ ^ (1 / (θ + 1))
  let W_max : ℝ := 2 + 2 * ‖B.B₂₂‖ + 2 * Real.exp ‖B.toCLM‖
  have hW_pos : 0 < W_max := by positivity
  let τ_max : ℝ := min 1 (min (ρ / (4 * (W_max + 1))) (δ₁ / (2 * W_max)))
  have hτ_max : 0 < τ_max := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  let r_max : ℝ := min (ρ / (2 * M_exp)) (δ₁ / 2)
  have hr_max : 0 < r_max := lt_min (by positivity) (by positivity)
  let δ : ℝ := min εc (min ((τ_max / (C_B + 1)) ^ (θ + 1))
    ((r_max / (C_B ^ θ + 1)) ^ ((θ + 1) / θ)))
  have hδ_pos : 0 < δ := lt_min hεc
    (lt_min (Real.rpow_pos_of_pos (div_pos hτ_max (by positivity)) _)
      (Real.rpow_pos_of_pos (div_pos hr_max (by positivity)) _))
  let C_Y := localYHolderSeminorm B Ω K₁ θ α u
  let C_Z := ∑ i : Fin d, localZHolderSeminorm B Ω K₁ i α u
  have hCY : 0 ≤ C_Y := localYHolderSeminorm_nonneg _ _ _ _ _ _
  have hCZ : 0 ≤ C_Z := Finset.sum_nonneg fun i _ ↦ localZHolderSeminorm_nonneg _ _ _ _ _ _
  have hB22α : 0 ≤ ‖B.B₂₂‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
  have hexpα : 0 ≤ Real.exp ‖B.toCLM‖ ^ α := Real.rpow_nonneg (Real.exp_nonneg _) _
  let C : ℝ := (2 * C_Y + C_Z * (2 + ‖B.B₂₂‖ ^ α + Real.exp ‖B.toCLM‖ ^ α)) * C_B ^ α
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨δ, hδ_pos, C, hC_nn, fun z hz h hh ↦ ?_⟩
  obtain ⟨w, τ, hw, hτ0, hτ_le, hmap⟩ := hconn h (hh.trans (min_le_left _ _))
  have hCB0 : 0 ≤ C_B := by dsimp [C_B]; positivity
  have hτ_le_τmax : τ ≤ τ_max := by
    have h2 := Real.rpow_le_rpow (norm_nonneg h)
      (hh.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (by positivity : 0 ≤ (1 : ℝ) / (θ + 1))
    rw [← Real.rpow_mul (by positivity : 0 ≤ τ_max / (C_B + 1)),
      mul_one_div_cancel (by linarith : θ + 1 ≠ 0), Real.rpow_one] at h2
    exact hτ_le.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans
      ((mul_le_mul_of_nonneg_right (by linarith : C_B ≤ C_B + 1) (by positivity)).trans_eq
        (mul_div_cancel₀ _ (by positivity : C_B + 1 ≠ 0))))
  have hτ1 : τ ≤ 1 := hτ_le_τmax.trans (min_le_left _ _)
  have haτθ : |τ ^ θ| = τ ^ θ := abs_of_nonneg (Real.rpow_nonneg hτ0 θ)
  have hτθ_le : τ ^ θ ≤ r_max := by
    have h2 := Real.rpow_le_rpow (norm_nonneg h)
      (hh.trans ((min_le_right _ _).trans (min_le_right _ _)))
      (div_nonneg hθ.le (by linarith : 0 ≤ θ + 1))
    rw [← Real.rpow_mul (by positivity : 0 ≤ r_max / (C_B ^ θ + 1)),
      div_mul_div_cancel₀ hθ.ne', div_self (by linarith : θ + 1 ≠ 0), Real.rpow_one] at h2
    have h3 : τ ^ θ ≤ C_B ^ θ * ‖h‖ ^ (θ / (θ + 1)) := by
      calc τ ^ θ ≤ (C_B * ‖h‖ ^ (1 / (θ + 1))) ^ θ := Real.rpow_le_rpow hτ0 hτ_le hθ.le
        _ = C_B ^ θ * (‖h‖ ^ (1 / (θ + 1))) ^ θ :=
            Real.mul_rpow hCB0 (Real.rpow_nonneg (norm_nonneg h) _)
        _ = C_B ^ θ * ‖h‖ ^ (θ / (θ + 1)) := by
            rw [← Real.rpow_mul (norm_nonneg h), one_div_mul_eq_div]
    exact h3.trans ((mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hCB0 _)).trans
      ((mul_le_mul_of_nonneg_right (by linarith : C_B ^ θ ≤ C_B ^ θ + 1) (by positivity)).trans_eq
        (mul_div_cancel₀ _ (by positivity : C_B ^ θ + 1 ≠ 0))))
  have hτW_r : τ * W_max ≤ min (ρ / 4) (δ₁ / 2) := by
    refine le_min ?_ ?_
    · have h1 := hτ_le_τmax.trans ((min_le_right _ _).trans (min_le_left _ _))
      calc τ * W_max ≤ (ρ / (4 * (W_max + 1))) * W_max := mul_le_mul_of_nonneg_right h1 hW_pos.le
        _ ≤ ρ / 4 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    · have h1 := hτ_le_τmax.trans ((min_le_right _ _).trans (min_le_right _ _))
      exact (mul_le_mul_of_nonneg_right h1 hW_pos.le).trans_eq (by field_simp)
  have hh_ρ4 : ‖h‖ ≤ ρ / 4 := by
    have h1 := hh.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hτm1 : τ_max ≤ 1 := min_le_left _ _
    have h2 : (τ_max / (C_B + 1)) ^ (θ + 1) ≤ τ_max / (C_B + 1) :=
      (Real.rpow_le_rpow_of_exponent_ge (div_pos hτ_max (by positivity))
        ((div_le_one (by positivity : 0 < C_B + 1)).mpr (by linarith))
        (by linarith : (1 : ℝ) ≤ θ + 1)).trans_eq (Real.rpow_one _)
    have h3 : ‖h‖ ≤ τ_max := h1.trans (h2.trans
      ((div_le_iff₀ (by positivity : 0 < C_B + 1)).mpr (by nlinarith)))
    exact h3.trans ((min_le_right _ _).trans ((min_le_left _ _).trans
      (by rw [div_le_iff₀ (by positivity : 0 < 4 * (W_max + 1))]; nlinarith)))
  obtain ⟨hmemΩ, hz₂_mem, hz₅_mem, hz₄_eq, hτθ_δ₁, hτw_δ₁, hB22_δ₁, hw'_δ₁,
    hm1, hm2, hm3, hm4⟩ := connectMap_step_bounds hρ hδ₁ hK₁Ω hthick
      (fun z' hz' ↦ le_trans (le_csSup hξ_bdd ⟨z', hz', rfl⟩) (le_add_of_nonneg_right zero_le_one))
      hR_pos hθ hw hτ0 hτ1 hτθ_le hτW_r hh_ρ4 hz (hmap z)
  refine ⟨hmemΩ, ?_⟩; rw [← hmap z]
  have hp_le_τ : ∀ {p : ℝ}, 1 ≤ p → τ ^ p ≤ τ := fun hp ↦
    (Real.rpow_le_rpow_of_exponent_ge' hτ0 hτ1 zero_le_one hp).trans_eq (Real.rpow_one τ)
  have hstepZ : ∀ {q : KolmogorovGroup B.toCLM} {v : VecSpace d} {s M : ℝ},
      (∀ k ≤ d, (⟨q.t, (q.ξ.1, q.ξ.2 + s • ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k),
        (v.ofLp i) • coordBasis i)⟩ : KolmogorovGroup B.toCLM) ∈ K₁) →
      |s| * ‖v‖ < δ₁ → |s| ≤ τ → ‖v‖ ≤ M → |u (expZB B v s q) - u q| ≤ C_Z * M ^ α * τ ^ α := by
    intro q v s M hqm hsd hst hvM
    have hb := abs_expZB_vec_sub_le hK₁ hK₁ne hK₁Ω hα huZ hqm hsd
    have hM0 : 0 ≤ M := (norm_nonneg v).trans hvM
    have hp : (|s| * ‖v‖) ^ α ≤ M ^ α * τ ^ α := by
      rw [Real.mul_rpow (abs_nonneg _) (norm_nonneg _), mul_comm]
      exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hvM hα.le)
        (Real.rpow_le_rpow (abs_nonneg _) hst hα.le) (by positivity)
        (Real.rpow_nonneg hM0 _)
    exact hb.trans ((mul_le_mul_of_nonneg_left hp hCZ).trans_eq (by ring))
  have hs1 : |u (trajZ₂ B w τ z) - u z| ≤ C_Z * τ ^ α := by
    have hb := abs_expZB_vec_sub_le hK₁ hK₁ne hK₁Ω hα huZ hm1
      (by rwa [abs_of_nonneg hτ0])
    simpa [trajZ₂_eq, abs_of_nonneg hτ0, hw] using hb
  have hs2 : |u (trajZ₃ B θ w τ z) - u (trajZ₂ B w τ z)| ≤ C_Y * τ ^ α := by
    have hb := abs_expYB_sub_le_localYHolderSeminorm hK₁ hK₁ne hK₁Ω hθ hα huY hz₂_mem
      (by rwa [haτθ])
    rwa [haτθ, ← Real.rpow_mul hτ0, mul_div_cancel₀ _ hθ.ne'] at hb
  have hs3 : |u (trajZ₄ B θ w τ z) - u (trajZ₃ B θ w τ z)| ≤ C_Z * τ ^ α := by
    have hb := abs_expZB_vec_sub_le hK₁ hK₁ne hK₁Ω hα huZ hm2
      (by rw [abs_neg, abs_of_nonneg hτ0]; exact hτw_δ₁)
    simpa [trajZ₄_eq, abs_of_nonneg hτ0, hw] using hb
  have hs4 : |u (trajZ₅ B θ w τ z) - u (trajZ₄ B θ w τ z)| ≤ C_Y * τ ^ α := by
    rw [abs_sub_comm, hz₄_eq]
    have hb := abs_expYB_sub_le_localYHolderSeminorm hK₁ hK₁ne hK₁Ω hθ hα huY hz₅_mem
      (by rwa [haτθ])
    rwa [haτθ, ← Real.rpow_mul hτ0, mul_div_cancel₀ _ hθ.ne'] at hb
  have hs5 : |u (trajZ₆ B θ w τ z) - u (trajZ₅ B θ w τ z)| ≤ C_Z * ‖B.B₂₂‖ ^ α * τ ^ α :=
    hstepZ hm3 (by rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg hτ0 _)]; exact hB22_δ₁)
      (by rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg hτ0 _)]; exact hp_le_τ (by linarith))
      ((B.B₂₂.le_opNorm w).trans_eq (by rw [hw, mul_one]))
  have hs6 : |u (connectMap B θ w τ z) - u (trajZ₆ B θ w τ z)| ≤
      C_Z * Real.exp ‖B.toCLM‖ ^ α * τ ^ α :=
    hstepZ hm4 (by rw [abs_of_nonneg (Real.rpow_nonneg hτ0 _)]; exact hw'_δ₁)
      (by rw [abs_of_nonneg (Real.rpow_nonneg hτ0 _)]; exact hp_le_τ (by linarith))
      (norm_wPrime_le hθ hτ0 hτ1 hw)
  have htel : |u (connectMap B θ w τ z) - u z| ≤
      (2 * C_Y + C_Z * (2 + ‖B.B₂₂‖ ^ α + Real.exp ‖B.toCLM‖ ^ α)) * τ ^ α := by
    calc |u (connectMap B θ w τ z) - u z|
      _ = |(u (connectMap B θ w τ z) - u (trajZ₆ B θ w τ z)) +
          ((u (trajZ₆ B θ w τ z) - u (trajZ₅ B θ w τ z)) +
          ((u (trajZ₅ B θ w τ z) - u (trajZ₄ B θ w τ z)) +
          ((u (trajZ₄ B θ w τ z) - u (trajZ₃ B θ w τ z)) +
          ((u (trajZ₃ B θ w τ z) - u (trajZ₂ B w τ z)) +
          (u (trajZ₂ B w τ z) - u z)))))| := by ring_nf
      _ ≤ |u (connectMap B θ w τ z) - u (trajZ₆ B θ w τ z)| +
          (|u (trajZ₆ B θ w τ z) - u (trajZ₅ B θ w τ z)| +
          (|u (trajZ₅ B θ w τ z) - u (trajZ₄ B θ w τ z)| +
          (|u (trajZ₄ B θ w τ z) - u (trajZ₃ B θ w τ z)| +
          (|u (trajZ₃ B θ w τ z) - u (trajZ₂ B w τ z)| +
          |u (trajZ₂ B w τ z) - u z|)))) :=
        (abs_add_le _ _).trans (add_le_add_right ((abs_add_le _ _).trans
          (add_le_add_right ((abs_add_le _ _).trans (add_le_add_right ((abs_add_le _ _).trans
            (add_le_add_right (abs_add_le _ _) _)) _)) _)) _)
      _ ≤ C_Z * Real.exp ‖B.toCLM‖ ^ α * τ ^ α + (C_Z * ‖B.B₂₂‖ ^ α * τ ^ α +
          (C_Y * τ ^ α + (C_Z * τ ^ α + (C_Y * τ ^ α + C_Z * τ ^ α)))) :=
        add_le_add hs6 (add_le_add hs5 (add_le_add hs4 (add_le_add hs3 (add_le_add hs2 hs1))))
      _ = (2 * C_Y + C_Z * (2 + ‖B.B₂₂‖ ^ α + Real.exp ‖B.toCLM‖ ^ α)) * τ ^ α := by ring
  have hτα : τ ^ α ≤ C_B ^ α * ‖h‖ ^ (α / (θ + 1)) := by
    calc τ ^ α ≤ (C_B * ‖h‖ ^ (1 / (θ + 1))) ^ α := Real.rpow_le_rpow hτ0 hτ_le hα.le
      _ = C_B ^ α * ‖h‖ ^ (α / (θ + 1)) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (norm_nonneg h),
            one_div_mul_eq_div]
  calc |u (connectMap B θ w τ z) - u z|
    _ ≤ (2 * C_Y + C_Z * (2 + ‖B.B₂₂‖ ^ α + Real.exp ‖B.toCLM‖ ^ α)) * τ ^ α := htel
    _ ≤ C * ‖h‖ ^ (α / (θ + 1)) := by
        dsimp only [C]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hτα (by positivity)

private lemma local_holder_v_le_min {B : BlockDrift d}
    {Ω K₀ K₁ : Set (KolmogorovGroup B.toCLM)} {ρ₁ α : ℝ} (hρ₁ : 0 < ρ₁) (hα : 0 < α)
    (hK₁ : IsCompact K₁) (hK₁ne : K₁.Nonempty) (hK₁Ω : K₁ ⊆ Ω)
    (hth₁ : ∀ z ∈ K₀, ∀ q : KolmogorovGroup B.toCLM, dist (z.t, z.ξ) (q.t, q.ξ) ≤ ρ₁ → q ∈ K₁)
    {u : KolmogorovGroup B.toCLM → ℝ} (huZ : ∀ i : Fin d, InLocalZHolder B Ω i α u)
    {p₂ z : KolmogorovGroup B.toCLM} (hp₂K₀ : p₂ ∈ K₀) {w : VecSpace d}
    (hw_ρ₁ : ‖w‖ ≤ ρ₁) (hw_δ₁ : |1| * ‖w‖ < domainExitRadius B Ω K₁)
    (hz_eq : expZB B w 1 p₂ = z) :
    |u z - u p₂| ≤ (∑ i : Fin d, localZHolderSeminorm B Ω K₁ i α u) * ‖w‖ ^ α := by
  have hmem : ∀ k ≤ d, (⟨p₂.t, (p₂.ξ.1, p₂.ξ.2 + (1 : ℝ) • ∑ i ∈ Finset.univ.filter
      (fun i : Fin d ↦ i.val < k), (w.ofLp i) • coordBasis i)⟩ : KolmogorovGroup B.toCLM) ∈ K₁ := by
    intro k _; refine hth₁ p₂ hp₂K₀ _ ?_
    rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm, sub_self, abs_zero, max_le_iff]
    refine ⟨hρ₁.le, ?_⟩
    let wk := ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k), (w.ofLp i) • coordBasis i
    have hd : ((p₂.ξ.1, p₂.ξ.2 + (1 : ℝ) • wk) : VecSpace d × VecSpace d) - p₂.ξ =
        ((0 : VecSpace d), wk) := by ext <;> simp
    rw [norm_sub_rev, hd]; simp only [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
    exact (norm_partial_coord_le w k).trans hw_ρ₁
  have h1 := abs_expZB_vec_sub_le hK₁ hK₁ne hK₁Ω hα huZ hmem hw_δ₁
  rwa [hz_eq, abs_one, one_mul] at h1

private lemma quarter_ratio_lt_third {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    C * (ε / (4 * (C + 1))) < ε / 3 := by
  rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith

/-- Base-regime local intrinsic Hölder functions ($0 < \alpha \le \min(1, \vartheta)$) are
continuous on $\Omega$. -/
theorem continuousOn_of_inLocalIntrinsicHolder_le_min {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α)
    (hmin : α ≤ min 1 θ) {u : KolmogorovGroup B.toCLM → ℝ}
    (hu : InLocalIntrinsicHolder B Ω θ α u) : ContinuousOn u Ω := by
  intro z₀ hz₀
  refine (continuousWithinAt_iff_continuousAt (hΩ.mem_nhds hz₀)).mpr ?_
  let e := homeomorphProdKolmogorovGroup B.toCLM
  have hc : ContinuousAt (u ∘ e.symm) (e z₀) := by
    rw [Metric.continuousAt_iff]; intro ε hε
    obtain ⟨huY, huZ⟩ := (inLocalIntrinsicHolder_iff_le_min B Ω hθ hα hmin u).mp hu
    obtain ⟨K₀, ρ₀, hρ₀, hK₀, hK₀ne, hsub₀, hK₀Ω, hth₀⟩ := exists_compact_thickening hΩ
      isCompact_singleton (Set.singleton_nonempty z₀) (Set.singleton_subset_iff.mpr hz₀)
    have hz₀K₀ : z₀ ∈ K₀ := hsub₀ rfl
    obtain ⟨K₁, ρ₁, hρ₁, hK₁, hK₁ne, hKK₁, hK₁Ω, hth₁⟩ :=
      exists_compact_thickening hΩ hK₀ hK₀ne hK₀Ω
    obtain ⟨δ₁, hδ₁_def⟩ : ∃ q, q = domainExitRadius B Ω K₁ := ⟨_, rfl⟩
    have hδ₁ : 0 < δ₁ := hδ₁_def ▸ domainExitRadius_pos hΩ hK₁ hK₁ne hK₁Ω
    obtain ⟨δ_x, hδ_x, C_x, hC_x, hx_loc⟩ :=
      local_holder_x_le_min hB hΩ hK₀ hK₀ne hK₀Ω hθ hα hmin hu
    obtain ⟨M₀, hM₀_def⟩ : ∃ q, q = ‖B.toCLM‖ * Real.exp ‖B.toCLM‖ * ‖z₀.ξ‖ + 1 := ⟨_, rfl⟩
    have hM₀ : 0 < M₀ := by rw [hM₀_def]; positivity
    have h1M₀ : 1 ≤ M₀ := by
      rw [hM₀_def]; linarith [mul_nonneg (mul_nonneg (norm_nonneg B.toCLM)
        (Real.exp_nonneg ‖B.toCLM‖)) (norm_nonneg z₀.ξ)]
    obtain ⟨CY, hCY_def⟩ : ∃ q, q = localYHolderSeminorm B Ω K₁ θ α u := ⟨_, rfl⟩
    obtain ⟨CZ, hCZ_def⟩ : ∃ q, q = ∑ i : Fin d, localZHolderSeminorm B Ω K₁ i α u := ⟨_, rfl⟩
    have hCY : 0 ≤ CY := hCY_def ▸ localYHolderSeminorm_nonneg _ _ _ _ _ _
    have hCZ : 0 ≤ CZ := hCZ_def ▸
      Finset.sum_nonneg fun i _ ↦ localZHolderSeminorm_nonneg _ _ _ _ _ _
    obtain ⟨r₁, hr₁_def⟩ : ∃ q, q = min 1 (min (ρ₀ / (2 * M₀)) (min (δ₁ / 2)
      (min (δ_x / (M₀ + 1)) (min (ρ₁ / (2 * (M₀ + 1))) (δ₁ / (2 * (M₀ + 1))))))) := ⟨_, rfl⟩
    obtain ⟨r₂, hr₂_def⟩ : ∃ q, q = min ((ε / (4 * (CY + 1))) ^ (θ / α))
      (min (((ε / (4 * (C_x + 1))) ^ ((θ + 1) / α)) / (M₀ + 1))
        (((ε / (4 * (CZ + 1))) ^ (1 / α)) / (M₀ + 1))) := ⟨_, rfl⟩
    have hr₁_pos : 0 < r₁ := by rw [hr₁_def]; positivity
    have hr₂_pos : 0 < r₂ := by rw [hr₂_def]; positivity
    refine ⟨min r₁ r₂, lt_min hr₁_pos hr₂_pos, fun p hp ↦ ?_⟩
    obtain ⟨z, hz_def⟩ : ∃ q : KolmogorovGroup B.toCLM, q = ⟨p.1, p.2⟩ := ⟨_, rfl⟩
    have hdt : |z.t - z₀.t| ≤ min r₁ r₂ := by
      rw [hz_def]; exact (le_max_left _ _).trans (Prod.dist_eq.symm.trans_le hp.le)
    have hdξ : ‖z.ξ - z₀.ξ‖ ≤ min r₁ r₂ := by
      rw [hz_def]; exact (le_max_right _ _).trans (Prod.dist_eq.symm.trans_le hp.le)
    have hr1 : min r₁ r₂ ≤ r₁ := min_le_left _ _
    have hr2 : min r₁ r₂ ≤ r₂ := min_le_right _ _
    obtain ⟨Δt, hΔt_def⟩ : ∃ q, q = z.t - z₀.t := ⟨_, rfl⟩
    have hΔt1 : |Δt| ≤ 1 := by
      rw [hΔt_def]; exact hdt.trans (hr1.trans (hr₁_def ▸ min_le_left _ _))
    have hΔt_ρ₀ : |Δt| * M₀ ≤ ρ₀ / 2 := by
      have h1 : |Δt| ≤ ρ₀ / (2 * M₀) := by
        rw [hΔt_def]; exact hdt.trans (hr1.trans (hr₁_def ▸ (min_le_right _ _).trans
          (min_le_left _ _)))
      exact (mul_le_mul_of_nonneg_right h1 hM₀.le).trans_eq (by field_simp)
    have hΔt_le_ρ₀ : |Δt| ≤ ρ₀ := by nlinarith [abs_nonneg Δt]
    have hΔt_δ₁ : |Δt| < δ₁ := by
      have h1 : |Δt| ≤ δ₁ / 2 := by
        rw [hΔt_def]; exact hdt.trans (hr1.trans (hr₁_def ▸ (min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _))))
      exact lt_of_le_of_lt h1 (half_lt_self hδ₁)
    obtain ⟨p₁, hp₁_def⟩ : ∃ q : KolmogorovGroup B.toCLM, q = expYB B Δt z₀ := ⟨_, rfl⟩
    have hp₁t : p₁.t = z.t := by simp [hp₁_def, hΔt_def]
    have hp₁ξ : ‖p₁.ξ - z₀.ξ‖ ≤ |Δt| * M₀ := by
      rw [hp₁_def]; calc ‖(expYB B Δt z₀).ξ - z₀.ξ‖
        _ ≤ |Δt| * ‖B.toCLM‖ * Real.exp ‖B.toCLM‖ * ‖z₀.ξ‖ := norm_exp_smul_sub_le B.toCLM hΔt1 z₀.ξ
        _ = |Δt| * (‖B.toCLM‖ * Real.exp ‖B.toCLM‖ * ‖z₀.ξ‖) := by ring
        _ ≤ |Δt| * M₀ := mul_le_mul_of_nonneg_left
            (by rw [hM₀_def]; linarith) (abs_nonneg Δt)
    have hdξ_ρ₀ : ‖z.ξ - z₀.ξ‖ ≤ ρ₀ := by
      have h1 : ‖z.ξ - z₀.ξ‖ ≤ ρ₀ / (2 * M₀) :=
        hdξ.trans (hr1.trans (hr₁_def ▸ (min_le_right _ _).trans (min_le_left _ _)))
      exact h1.trans ((div_le_iff₀ (by positivity : 0 < 2 * M₀)).mpr (by nlinarith))
    have hp₁K₀ : p₁ ∈ K₀ := hth₀ z₀ rfl p₁ (by
      rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm, hp₁t, abs_sub_comm z₀.t z.t, max_le_iff]
      exact ⟨hΔt_def ▸ hΔt_le_ρ₀, by rw [norm_sub_rev]; linarith⟩)
    obtain ⟨h, hh_def⟩ : ∃ q : VecSpace d, q = z.ξ.1 - p₁.ξ.1 := ⟨_, rfl⟩
    have hh_le : ‖h‖ ≤ (M₀ + 1) * min r₁ r₂ := by
      have h1 : ‖h‖ ≤ ‖z.ξ - z₀.ξ‖ + ‖p₁.ξ - z₀.ξ‖ := by
        rw [hh_def]; exact (norm_sub_le_norm_sub_add_norm_sub z.ξ.1 z₀.ξ.1 p₁.ξ.1).trans
          (add_le_add (norm_fst_le (z.ξ - z₀.ξ))
            (by rw [norm_sub_rev]; exact norm_fst_le (p₁.ξ - z₀.ξ)))
      rw [← hΔt_def] at hdt; nlinarith [abs_nonneg Δt]
    have hh_δx : ‖h‖ ≤ δ_x :=
      (hh_le.trans (mul_le_mul_of_nonneg_left (hr1.trans (hr₁_def ▸ (min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
        (by positivity))).trans_eq (mul_div_cancel₀ _ (by positivity))
    obtain ⟨p₂, hp₂_def⟩ : ∃ q : KolmogorovGroup B.toCLM, q = ⟨z.t, (z.ξ.1, p₁.ξ.2)⟩ := ⟨_, rfl⟩
    have hp₂_eq : p₂ = ⟨p₁.t, (p₁.ξ.1 + h, p₁.ξ.2)⟩ := by ext <;> simp [hp₂_def, hp₁t, hh_def]
    have hp₂K₀ : p₂ ∈ K₀ := by
      refine hth₀ z₀ rfl p₂ ?_
      rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm, hp₂_def, abs_sub_comm z₀.t z.t, max_le_iff]
      have hd2 : ‖z₀.ξ - (⟨z.t, (z.ξ.1, p₁.ξ.2)⟩ : KolmogorovGroup B.toCLM).ξ‖ ≤
          max ‖z.ξ - z₀.ξ‖ ‖p₁.ξ - z₀.ξ‖ := by
        rw [norm_sub_rev]
        have : (⟨z.t, (z.ξ.1, p₁.ξ.2)⟩ : KolmogorovGroup B.toCLM).ξ - z₀.ξ =
            (z.ξ.1 - z₀.ξ.1, p₁.ξ.2 - z₀.ξ.2) := by ext <;> simp
        rw [this]; exact (Prod.norm_mk _ _).le.trans
          (max_le_max (norm_fst_le (z.ξ - z₀.ξ)) (norm_snd_le (p₁.ξ - z₀.ξ)))
      exact ⟨hΔt_def ▸ hΔt_le_ρ₀, hd2.trans (max_le hdξ_ρ₀ (by linarith))⟩
    obtain ⟨w, hw_def⟩ : ∃ q : VecSpace d, q = z.ξ.2 - p₁.ξ.2 := ⟨_, rfl⟩
    have hw_le : ‖w‖ ≤ (M₀ + 1) * min r₁ r₂ := by
      have h1 : ‖w‖ ≤ ‖z.ξ - z₀.ξ‖ + ‖p₁.ξ - z₀.ξ‖ := by
        rw [hw_def]; exact (norm_sub_le_norm_sub_add_norm_sub z.ξ.2 z₀.ξ.2 p₁.ξ.2).trans
          (add_le_add (norm_snd_le (z.ξ - z₀.ξ))
            (by rw [norm_sub_rev]; exact norm_snd_le (p₁.ξ - z₀.ξ)))
      rw [← hΔt_def] at hdt; nlinarith [abs_nonneg Δt]
    have hw_ρ₁ : ‖w‖ ≤ ρ₁ := by
      have h1 := hr1.trans (hr₁_def ▸ (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
      have : (M₀ + 1) * min r₁ r₂ ≤ ρ₁ / 2 :=
        (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq
          (by field_simp [show M₀ + 1 ≠ 0 by positivity])
      linarith
    have hw_δ₁ : |1| * ‖w‖ < δ₁ := by
      rw [abs_one, one_mul]
      have h1 := hr1.trans (hr₁_def ▸ (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
      have : (M₀ + 1) * min r₁ r₂ ≤ δ₁ / 2 :=
        (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq
          (by field_simp [show M₀ + 1 ≠ 0 by positivity])
      linarith [half_lt_self hδ₁]
    have hz_eq : expZB B w 1 p₂ = z := by ext <;> simp [hp₂_def, hw_def]
    have hb1 : |u p₁ - u z₀| < ε / 3 := by
      have h1 := abs_expYB_sub_le_localYHolderSeminorm hK₁ hK₁ne hK₁Ω hθ hα huY (hKK₁ hz₀K₀)
        (hδ₁_def ▸ hΔt_δ₁)
      rw [← hp₁_def, ← hCY_def] at h1
      have hp := Real.rpow_le_rpow (abs_nonneg _)
        (hdt.trans (hr2.trans (hr₂_def ▸ min_le_left _ _))) (div_nonneg hα.le hθ.le)
      rw [← Real.rpow_mul (by positivity : 0 ≤ ε / (4 * (CY + 1))),
        div_mul_div_cancel₀ hα.ne', div_self hθ.ne', Real.rpow_one, ← hΔt_def] at hp
      exact (h1.trans (mul_le_mul_of_nonneg_left hp hCY)).trans_lt (quarter_ratio_lt_third hCY hε)
    have hb2 : |u p₂ - u p₁| < ε / 3 := by
      have h1 := (hx_loc p₁ hp₁K₀ h hh_δx).2; rw [← hp₂_eq] at h1
      have hle : (M₀ + 1) * min r₁ r₂ ≤ (ε / (4 * (C_x + 1))) ^ ((θ + 1) / α) :=
        (mul_le_mul_of_nonneg_left
          (hr2.trans (hr₂_def ▸ (min_le_right _ _).trans (min_le_left _ _)))
          (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity : M₀ + 1 ≠ 0))
      have hp := Real.rpow_le_rpow (norm_nonneg h) (hh_le.trans hle)
        (div_nonneg hα.le (by linarith : 0 ≤ θ + 1))
      rw [← Real.rpow_mul (by positivity : 0 ≤ ε / (4 * (C_x + 1))),
        div_mul_div_cancel₀ hα.ne', div_self (by linarith : θ + 1 ≠ 0), Real.rpow_one] at hp
      exact (h1.trans (mul_le_mul_of_nonneg_left hp hC_x)).trans_lt (quarter_ratio_lt_third hC_x hε)
    have hb3 : |u z - u p₂| < ε / 3 := by
      have h1 := local_holder_v_le_min hρ₁ hα hK₁ hK₁ne hK₁Ω hth₁ huZ hp₂K₀
        hw_ρ₁ (hδ₁_def ▸ hw_δ₁) hz_eq
      rw [← hCZ_def] at h1
      have hle : (M₀ + 1) * min r₁ r₂ ≤ (ε / (4 * (CZ + 1))) ^ (1 / α) :=
        (mul_le_mul_of_nonneg_left
          (hr2.trans (hr₂_def ▸ (min_le_right _ _).trans (min_le_right _ _)))
          (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity : M₀ + 1 ≠ 0))
      have hp := Real.rpow_le_rpow (norm_nonneg w) (hw_le.trans hle) hα.le
      rw [← Real.rpow_mul (by positivity : 0 ≤ ε / (4 * (CZ + 1))),
        one_div_mul_cancel hα.ne', Real.rpow_one] at hp
      exact (h1.trans (mul_le_mul_of_nonneg_left hp hCZ)).trans_lt (quarter_ratio_lt_third hCZ hε)
    have htri : |u z - u z₀| ≤ |u z - u p₂| + (|u p₂ - u p₁| + |u p₁ - u z₀|) := by
      have : u z - u z₀ = (u z - u p₂) + ((u p₂ - u p₁) + (u p₁ - u z₀)) := by ring
      rw [this]; exact (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
    have hgoal : |u z - u z₀| < ε := by linarith
    rwa [hz_def] at hgoal
  convert hc.comp e.continuous.continuousAt using 1; ext z; simp [e]

end LocalSpatialHolderAndContinuity

end Papers.arxiv_2309_16350
