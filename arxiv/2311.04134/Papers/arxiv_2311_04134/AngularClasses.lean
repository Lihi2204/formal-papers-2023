module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel D. Contreras, Santiago
   Díaz-Madrigal, Pavel Gumenyuk, "Centralizers of non-elliptic univalent self-maps and the
   embeddability problem in the unit disc", arXiv:2311.04134, https://arxiv.org/abs/2311.04134.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_04134.ExponentialIntertwining
public import PaperLib.Analysis.Complex.AngularDerivative
public import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Angular Limits at Infinity and Higher-Order Angular Classes (`arXiv:2311.04134`)

Formalizes nontangential limit algebra, Cayley transfer at `∞` (`ℍ`), angular classes
`C_A^p(σ)`, `C_A^∞(σ)`, `C_A^p(∞)`, `C_A^∞(∞)`, and periodic perturbations
(`main.tex` §5 and §7, lines 875–935, 1248–1266, 1288–1293,
1433–1471). Source discrepancies: None.
-/

public section
noncomputable section
namespace Papers.arxiv_2311_04134

open Bornology Complex Filter Function Metric Set Topology

/-! ### Section 1: Nontangential Limit Algebra -/
section NontangentialAlgebra

private lemma hnl_mp {f : ℂ → ℂ} {ω L : ℂ} (h : HasNontangentialLimit f ω L) {M : ℝ}
    (hM : 1 < M) : Tendsto f (𝓝[stolzRegion ω M] ω) (𝓝 L) := hasNontangentialLimit_iff.mp h M hM
private lemma hnl_mpr {f : ℂ → ℂ} {ω L : ℂ}
    (h : ∀ M > 1, Tendsto f (𝓝[stolzRegion ω M] ω) (𝓝 L)) : HasNontangentialLimit f ω L :=
  hasNontangentialLimit_iff.mpr h
private lemma sub_ne_zero_of_mem_unitDisc {z σ : ℂ} (hz : z ∈ unitDisc) (hσ : ‖σ‖ = 1) :
    z - σ ≠ 0 := fun h ↦ lt_irrefl (1 : ℝ) <| by
  have hlt := mem_unitDisc_iff.mp hz; rwa [sub_eq_zero.mp h, hσ] at hlt
private lemma one_sub_ne_zero_of_mem_unitDisc {z : ℂ} (hz : z ∈ unitDisc) : 1 - z ≠ 0 :=
  fun h ↦ sub_ne_zero_of_mem_unitDisc hz norm_one (by linear_combination -h)
private lemma tendsto_stolz_id {ω : ℂ} {M : ℝ} :
    Tendsto (fun z : ℂ ↦ z) (𝓝[stolzRegion ω M] ω) (𝓝 ω) :=
  tendsto_id.mono_left nhdsWithin_le_nhds
private lemma diffOn_sub_pow (σ : ℂ) : ∀ n : ℕ, DifferentiableOn ℂ (fun z ↦ (z - σ) ^ n) unitDisc
  | 0 => by simp [differentiableOn_const]
  | n + 1 => ((diffOn_sub_pow σ n).mul (differentiableOn_id.sub
      (differentiableOn_const σ))).congr fun _ _ ↦ by simp [pow_succ]

theorem hasNontangentialLimit_congr' {f g : ℂ → ℂ} {ω L : ℂ}
    (hfg : ∀ M > 1, f =ᶠ[𝓝[stolzRegion ω M] ω] g) (hf : HasNontangentialLimit f ω L) :
    HasNontangentialLimit g ω L := hnl_mpr fun M hM ↦ (hnl_mp hf hM).congr' (hfg M hM)
theorem hasNontangentialLimit_congr_unitDisc {f g : ℂ → ℂ} {ω L : ℂ} (hfg : EqOn f g unitDisc)
    (hf : HasNontangentialLimit f ω L) : HasNontangentialLimit g ω L :=
  hasNontangentialLimit_congr' (fun M _ ↦
    eventually_nhdsWithin_of_forall fun _ hz ↦ hfg (stolzRegion_subset_ball ω M hz)) hf
theorem hasNontangentialLimit_eq {f : ℂ → ℂ} {ω L₁ L₂ : ℂ} (hω : ‖ω‖ = 1)
    (h₁ : HasNontangentialLimit f ω L₁) (h₂ : HasNontangentialLimit f ω L₂) : L₁ = L₂ :=
  h₁.unique hω h₂
theorem hasNontangentialLimit_add {f g : ℂ → ℂ} {ω L₁ L₂ : ℂ} (hf : HasNontangentialLimit f ω L₁)
    (hg : HasNontangentialLimit g ω L₂) : HasNontangentialLimit (fun z ↦ f z + g z) ω (L₁ + L₂) :=
  hnl_mpr fun _ hM ↦ (hnl_mp hf hM).add (hnl_mp hg hM)
theorem hasNontangentialLimit_sub {f g : ℂ → ℂ} {ω L₁ L₂ : ℂ} (hf : HasNontangentialLimit f ω L₁)
    (hg : HasNontangentialLimit g ω L₂) : HasNontangentialLimit (fun z ↦ f z - g z) ω (L₁ - L₂) :=
  hnl_mpr fun _ hM ↦ (hnl_mp hf hM).sub (hnl_mp hg hM)
theorem hasNontangentialLimit_neg {f : ℂ → ℂ} {ω L : ℂ} (hf : HasNontangentialLimit f ω L) :
    HasNontangentialLimit (fun z ↦ -f z) ω (-L) := hnl_mpr fun _ hM ↦ (hnl_mp hf hM).neg
theorem hasNontangentialLimit_mul {f g : ℂ → ℂ} {ω L₁ L₂ : ℂ} (hf : HasNontangentialLimit f ω L₁)
    (hg : HasNontangentialLimit g ω L₂) : HasNontangentialLimit (fun z ↦ f z * g z) ω (L₁ * L₂) :=
  hnl_mpr fun _ hM ↦ (hnl_mp hf hM).mul (hnl_mp hg hM)
theorem hasNontangentialLimit_div {f g : ℂ → ℂ} {ω L₁ L₂ : ℂ} (hf : HasNontangentialLimit f ω L₁)
    (hg : HasNontangentialLimit g ω L₂) (hL₂ : L₂ ≠ 0) :
    HasNontangentialLimit (fun z ↦ f z / g z) ω (L₁ / L₂) :=
  hnl_mpr fun _ hM ↦ (hnl_mp hf hM).div (hnl_mp hg hM) hL₂
theorem hasNontangentialLimit_smul {𝕜 : Type*} [SMul 𝕜 ℂ] [ContinuousConstSMul 𝕜 ℂ] (c : 𝕜)
    {f : ℂ → ℂ} {ω L : ℂ} (hf : HasNontangentialLimit f ω L) :
    HasNontangentialLimit (fun z ↦ c • f z) ω (c • L) :=
  hnl_mpr fun _ hM ↦ (hnl_mp hf hM).const_smul c
theorem hasNontangentialLimit_const_mul (c : ℂ) {f : ℂ → ℂ} {ω L : ℂ}
    (hf : HasNontangentialLimit f ω L) : HasNontangentialLimit (fun z ↦ c * f z) ω (c * L) :=
  hnl_mpr fun _ hM ↦ (hnl_mp hf hM).const_mul c
theorem hasNontangentialLimit_pow {f : ℂ → ℂ} {ω L : ℂ} (hf : HasNontangentialLimit f ω L)
    (n : ℕ) : HasNontangentialLimit (fun z ↦ f z ^ n) ω (L ^ n) :=
  hnl_mpr fun _ hM ↦ (hnl_mp hf hM).pow n
theorem hasNontangentialLimit_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {ω : ℂ}
    {L : ι → ℂ} (hf : ∀ i ∈ s, HasNontangentialLimit (f i) ω (L i)) :
    HasNontangentialLimit (fun z ↦ ∑ i ∈ s, f i z) ω (∑ i ∈ s, L i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hasNontangentialLimit_const 0 ω
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact hasNontangentialLimit_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
theorem hasNontangentialLimit_sub_const (ω c : ℂ) :
    HasNontangentialLimit (fun z ↦ z - c) ω (ω - c) :=
  hnl_mpr fun _ _ ↦ tendsto_stolz_id.sub tendsto_const_nhds
theorem hasNontangentialLimit_comp_tendsto {h f : ℂ → ℂ} {ω b L : ℂ} (hh : Tendsto h (𝓝 b) (𝓝 L))
    (hf : HasNontangentialLimit f ω b) : HasNontangentialLimit (h ∘ f) ω L :=
  hnl_mpr fun _ hM ↦ hh.comp (hnl_mp hf hM)
theorem hasNontangentialLimit_comp_of_mapsTo {f g : ℂ → ℂ} {ω η L : ℂ}
    (hg : ∀ M > 1, ∃ M' > 1, Tendsto g (𝓝[stolzRegion ω M] ω) (𝓝[stolzRegion η M'] η))
    (hf : HasNontangentialLimit f η L) : HasNontangentialLimit (f ∘ g) ω L :=
  hnl_mpr fun M hM ↦ let ⟨_, hM', hgM⟩ := hg M hM; (hnl_mp hf hM').comp hgM

end NontangentialAlgebra

/-! ### Section 2: Cayley Transfer and Angular Limits at Infinity (`ℍ`) -/
section CayleyAndUHPInfty

/-- Cayley transform `z ↦ i * (1 + z) / (1 - z)` mapping `unitDisc` onto `upperHalfPlaneSet`. -/
@[expose] def cayleyDiscToUHP (z : ℂ) : ℂ := I * (1 + z) / (1 - z)
lemma cayleyDiscToUHP_def : cayleyDiscToUHP = fun z : ℂ ↦ I * (1 + z) / (1 - z) := rfl
@[simp, grind =] lemma cayleyDiscToUHP_zero : cayleyDiscToUHP 0 = I := by simp [cayleyDiscToUHP]
/-- Inverse Cayley transform `w ↦ (w - i) / (w + i)` mapping `upperHalfPlaneSet` onto `unitDisc`. -/
@[expose] def cayleyUHPToDisc (w : ℂ) : ℂ := (w - I) / (w + I)
lemma cayleyUHPToDisc_def : cayleyUHPToDisc = fun w : ℂ ↦ (w - I) / (w + I) := rfl
@[simp, grind =] lemma cayleyUHPToDisc_I : cayleyUHPToDisc I = 0 := by simp [cayleyUHPToDisc]
theorem bijOn_cayleyDiscToUHP : BijOn cayleyDiscToUHP unitDisc upperHalfPlaneSet :=
  TauCeti.bijOn_I_mul_one_add_div_one_sub_ball
theorem bijOn_cayleyUHPToDisc : BijOn cayleyUHPToDisc upperHalfPlaneSet unitDisc :=
  TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet
lemma cayleyDiscToUHP_mem_upperHalfPlaneSet {z : ℂ} (hz : z ∈ unitDisc) :
    cayleyDiscToUHP z ∈ upperHalfPlaneSet := bijOn_cayleyDiscToUHP.mapsTo hz
lemma cayleyUHPToDisc_mem_unitDisc {w : ℂ} (hw : w ∈ upperHalfPlaneSet) :
    cayleyUHPToDisc w ∈ unitDisc := bijOn_cayleyUHPToDisc.mapsTo hw
@[simp] lemma cayleyDiscToUHP_cayleyUHPToDisc {w : ℂ} (hw : w + I ≠ 0) :
    cayleyDiscToUHP (cayleyUHPToDisc w) = w := TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub hw
@[simp] lemma cayleyUHPToDisc_cayleyDiscToUHP {z : ℂ} (hz : z ≠ 1) :
    cayleyUHPToDisc (cayleyDiscToUHP z) = z := by
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  rw [cayleyUHPToDisc_def, cayleyDiscToUHP_def]; field_simp [h1z, I_ne_zero]; ring
lemma differentiableOn_cayleyDiscToUHP : DifferentiableOn ℂ cayleyDiscToUHP unitDisc :=
  ((differentiableOn_const I).mul ((differentiableOn_const 1).add differentiableOn_id)).div
    ((differentiableOn_const 1).sub differentiableOn_id) fun _ ↦ one_sub_ne_zero_of_mem_unitDisc
lemma differentiableOn_cayleyUHPToDisc : DifferentiableOn ℂ cayleyUHPToDisc upperHalfPlaneSet :=
  TauCeti.differentiableOn_sub_I_div_add_I_im_nonneg.mono
    fun _ hw ↦ (mem_upperHalfPlaneSet_iff.mp hw).le
lemma cayleyDiscToUHP_add_I {z : ℂ} (hz : z ≠ 1) : cayleyDiscToUHP z + I = 2 * I / (1 - z) := by
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm; rw [cayleyDiscToUHP_def]; field_simp [h1z]; ring
lemma norm_cayleyDiscToUHP_add_I {z : ℂ} (hz : z ≠ 1) : ‖cayleyDiscToUHP z + I‖ = 2 / ‖1 - z‖ := by
  rw [cayleyDiscToUHP_add_I hz, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
lemma im_cayleyDiscToUHP (z : ℂ) : (cayleyDiscToUHP z).im = (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 := by
  dsimp only [cayleyDiscToUHP]; rw [mul_div_assoc, I_mul_im, div_re, Complex.normSq_eq_norm_sq,
    ← add_div]; congr 1; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [add_re, one_re, add_im, one_im, sub_re, sub_im]; ring
lemma cayleyUHPToDisc_sub_one {w : ℂ} (hw : w + I ≠ 0) :
    cayleyUHPToDisc w - 1 = -(2 * I) / (w + I) := by rw [cayleyUHPToDisc_def]; field_simp [hw]; ring
lemma cayleyUHPToDisc_ne_one {w : ℂ} (hw : w + I ≠ 0) : cayleyUHPToDisc w ≠ 1 := fun h ↦ by
  have h1 := cayleyUHPToDisc_sub_one hw; rw [h, sub_self, eq_comm, div_eq_zero_iff] at h1
  simp [I_ne_zero, hw] at h1
lemma norm_cayleyDiscToUHP_le {z : ℂ} (hz : z ∈ unitDisc) : ‖cayleyDiscToUHP z‖ ≤ 2 / ‖1 - z‖ := by
  rw [cayleyDiscToUHP_def, norm_div, norm_mul, Complex.norm_I, one_mul]
  gcongr; exact (norm_add_le 1 z).trans (by rw [norm_one]; linarith [mem_unitDisc_iff.mp hz])
lemma inv_mul_lt_im_cayleyDiscToUHP {z : ℂ} {M : ℝ} (hM : 0 < M) (hz : z ∈ stolzRegion 1 M) :
    1 / (M * ‖1 - z‖) < (cayleyDiscToUHP z).im := by
  obtain ⟨hb, hs⟩ := mem_stolzRegion_iff.mp hz
  have h1z : 0 < ‖1 - z‖ := norm_pos_iff.mpr (one_sub_ne_zero_of_mem_unitDisc hb)
  rw [im_cayleyDiscToUHP, div_lt_div_iff₀ (mul_pos hM h1z) (pow_pos h1z 2)]
  nlinarith [mul_lt_mul_of_pos_right hs h1z, norm_nonneg z, sub_pos.mpr (mem_ball_zero_iff.mp hb)]
private lemma tendsto_cayleyUHPToDisc_sector {K : ℝ} :
    Tendsto cayleyUHPToDisc (cobounded ℂ ⊓ 𝓟 {w ∈ upperHalfPlaneSet | ‖w‖ ≤ K * w.im})
      (𝓝[stolzRegion 1 (K + 1)] 1) := by
  refine tendsto_nhdsWithin_iff.mpr
    ⟨TauCeti.tendsto_sub_I_div_add_I_cobounded.mono_left inf_le_left, ?_⟩
  filter_upwards [(tendsto_norm_cobounded_atTop (E := ℂ)).mono_left inf_le_left
      |>.eventually_ge_atTop (max K 1), mem_inf_of_right (mem_principal_self _)]
    with w hKw ⟨hw, hsec⟩
  have him : 1 ≤ w.im := by
    have := (le_max_left K 1).trans hKw; have := (le_max_right K 1).trans hKw
    cases le_or_gt K 0 <;> nlinarith [show 0 < w.im from mem_upperHalfPlaneSet_iff.mp hw]
  have hwi := TauCeti.add_I_ne_zero_of_im_nonneg (mem_upperHalfPlaneSet_iff.mp hw).le
  set z := cayleyUHPToDisc w; have hz := cayleyUHPToDisc_mem_unitDisc hw
  have hz1 : ‖z‖ < 1 := mem_unitDisc_iff.mp hz
  have h1z : 0 < ‖1 - z‖ := norm_pos_iff.mpr (one_sub_ne_zero_of_mem_unitDisc hz)
  have hbd : 2 / ‖1 - z‖ ≤ (K + 1) * ((1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2) := by
    rw [← norm_cayleyDiscToUHP_add_I (cayleyUHPToDisc_ne_one hwi), ← im_cayleyDiscToUHP,
      cayleyDiscToUHP_cayleyUHPToDisc hwi]
    exact (norm_add_le w I).trans (by rw [Complex.norm_I]; linarith)
  have hmul := mul_le_mul_of_nonneg_right hbd (pow_nonneg h1z.le 2); field_simp [h1z.ne'] at hmul
  have hK1 : 1 ≤ K := by nlinarith [Complex.im_le_norm w]
  exact mem_stolzRegion_iff.mpr ⟨hz, by
    nlinarith [mul_pos (show 0 < K + 1 by linarith) (sq_pos_of_pos (sub_pos.mpr hz1))]⟩
private lemma tendsto_cayleyDiscToUHP_stolz_sector {M : ℝ} (hM : 1 < M) :
    Tendsto cayleyDiscToUHP (𝓝[stolzRegion 1 M] 1)
      (cobounded ℂ ⊓ 𝓟 {w ∈ upperHalfPlaneSet | ‖w‖ ≤ (2 * M + 1) * w.im}) := by
  refine tendsto_inf.mpr ⟨TauCeti.tendsto_I_mul_one_add_div_one_sub_nhdsNE_one.mono_left
      (nhdsWithin_mono 1 fun _ hz ↦ sub_ne_zero.mp (sub_ne_zero_of_mem_unitDisc
        (mem_stolzRegion_iff.mp hz).1 norm_one)), tendsto_principal.mpr ?_⟩
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (1 : ℂ) (one_div_pos.mpr (by linarith))),
    self_mem_nhdsWithin] with z hbz hz
  have hb := (mem_stolzRegion_iff.mp hz).1; set w := cayleyDiscToUHP z
  have h1z : 0 < ‖1 - z‖ := norm_pos_iff.mpr (one_sub_ne_zero_of_mem_unitDisc hb)
  have hbz' : ‖1 - z‖ ≤ 1 / M := by
    rw [← norm_sub_rev z 1, ← dist_eq_norm]; exact (Metric.mem_ball.mp hbz).le
  have hsmall : M * ‖1 - z‖ ≤ 1 := (le_div_iff₀' (by linarith : 0 < M)).mp hbz'
  have him := inv_mul_lt_im_cayleyDiscToUHP (by linarith) hz
  have him1 : 1 < w.im := ((le_div_iff₀ (mul_pos (by linarith) h1z)).mpr (by linarith)).trans_lt him
  have hadd : ‖w + I‖ < 2 * M * w.im := by
    rw [norm_cayleyDiscToUHP_add_I (sub_ne_zero.mp (sub_ne_zero_of_mem_unitDisc hb norm_one)),
      show (2 : ℝ) / ‖1 - z‖ = 2 * M * (1 / (M * ‖1 - z‖)) by field_simp [show M ≠ 0 by linarith]]
    exact mul_lt_mul_of_pos_left him (by linarith)
  have htri : ‖w‖ ≤ ‖w + I‖ + 1 := by
    simpa [add_sub_cancel_right, Complex.norm_I] using norm_sub_le (w + I) I
  exact ⟨cayleyDiscToUHP_mem_upperHalfPlaneSet hb, by linarith⟩
private lemma tendsto_cayley_sector_iff {g : ℂ → ℂ} {F : Filter ℂ} :
    (∀ M > 1, Tendsto (g ∘ cayleyDiscToUHP) (𝓝[stolzRegion 1 M] 1) F) ↔
      ∀ K > 1, Tendsto g (cobounded ℂ ⊓ 𝓟 {w ∈ upperHalfPlaneSet | ‖w‖ ≤ K * w.im}) F := by
  refine ⟨fun hg K _ ↦ ((hg (K + 1) (by linarith)).comp tendsto_cayleyUHPToDisc_sector).congr'
      ?_, fun hsec M hM ↦
      (hsec (2 * M + 1) (by linarith)).comp (tendsto_cayleyDiscToUHP_stolz_sector hM)⟩
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with w ⟨hw_mem, _⟩
  exact congrArg g (cayleyDiscToUHP_cayleyUHPToDisc
    (TauCeti.add_I_ne_zero_of_im_nonneg (mem_upperHalfPlaneSet_iff.mp hw_mem).le))

/-- `f` has **angular limit** `L` at `∞` in `ℍ` if `f ∘ cayleyDiscToUHP → L` nontangentially. -/
@[expose] def HasAngularLimitUHPInfty (f : ℂ → ℂ) (L : ℂ) : Prop :=
  HasNontangentialLimit (f ∘ cayleyDiscToUHP) 1 L
/-- Characterization of `HasAngularLimitUHPInfty` by sectors `{w ∈ ℍ | ‖w‖ ≤ K * w.im}`. -/
theorem hasAngularLimitUHPInfty_iff_sector {f : ℂ → ℂ} {L : ℂ} : HasAngularLimitUHPInfty f L ↔
    ∀ K > 1, Tendsto f (cobounded ℂ ⊓ 𝓟 {w ∈ upperHalfPlaneSet | ‖w‖ ≤ K * w.im}) (𝓝 L) :=
  hasNontangentialLimit_iff.trans tendsto_cayley_sector_iff
/-- Characterization of `HasAngularLimitUHPInfty` by Stolz sectors `{w ∈ ℍ | |w.re| ≤ K * w.im}`. -/
theorem hasAngularLimitUHPInfty_iff_re_sector {f : ℂ → ℂ} {L : ℂ} :
    HasAngularLimitUHPInfty f L ↔ ∀ K > 0, Tendsto f
        (cobounded ℂ ⊓ 𝓟 {w ∈ upperHalfPlaneSet | |w.re| ≤ K * w.im}) (𝓝 L) := by
  rw [hasAngularLimitUHPInfty_iff_sector]
  refine ⟨fun h K _ ↦ (h (K + 1) (by linarith)).mono_left (inf_le_inf_left _ (principal_mono.mpr
      fun w ⟨hw, hre⟩ ↦ ?_)), fun h K hK ↦ (h K (by linarith)).mono_left (inf_le_inf_left _
      (principal_mono.mpr fun w ⟨hw, hnorm⟩ ↦ ⟨hw, (Complex.abs_re_le_norm w).trans hnorm⟩))⟩
  have hnorm := Complex.norm_le_abs_re_add_abs_im w
  rw [abs_of_pos (mem_upperHalfPlaneSet_iff.mp hw)] at hnorm; exact ⟨hw, by linarith⟩
/-- An angular limit at `∞` implies the vertical-ray limit `f (x + I * y) → L` as `y → +∞`. -/
theorem tendsto_ray_of_hasAngularLimitUHPInfty {f : ℂ → ℂ} {L : ℂ}
    (hf : HasAngularLimitUHPInfty f L) (x : ℝ) : Tendsto (fun y : ℝ ↦ f (x + I * y)) atTop (𝓝 L) :=
  ((hasAngularLimitUHPInfty_iff_re_sector.mp hf) 1 one_pos).comp <| tendsto_inf.mpr
    ⟨tendsto_norm_atTop_iff_cobounded.mp (tendsto_atTop_mono (fun y : ℝ ↦ by
        simpa using Complex.im_le_norm (x + I * y)) tendsto_id), tendsto_principal.mpr <| by
      filter_upwards [eventually_ge_atTop (max |x| 1)] with y hy
      have := (le_max_right |x| 1).trans hy; have := (le_max_left |x| 1).trans hy
      exact ⟨by simp [mem_upperHalfPlaneSet_iff]; linarith, by simpa [one_mul]⟩⟩
/-- An angular limit at `∞` implies the vertical limit `f (I * y) → L` as `y → +∞`. -/
theorem tendsto_vertical_of_hasAngularLimitUHPInfty {f : ℂ → ℂ} {L : ℂ}
    (hf : HasAngularLimitUHPInfty f L) : Tendsto (fun y : ℝ ↦ f (I * y)) atTop (𝓝 L) := by
  simpa using tendsto_ray_of_hasAngularLimitUHPInfty hf 0
lemma HasAngularLimitUHPInfty.unique {f : ℂ → ℂ} {L₁ L₂ : ℂ} (h₁ : HasAngularLimitUHPInfty f L₁)
    (h₂ : HasAngularLimitUHPInfty f L₂) : L₁ = L₂ := hasNontangentialLimit_eq norm_one h₁ h₂
theorem hasAngularLimitUHPInfty_const (c : ℂ) : HasAngularLimitUHPInfty (fun _ ↦ c) c :=
  hasNontangentialLimit_const c 1
theorem not_hasAngularLimitUHPInfty_zero_one : ¬ HasAngularLimitUHPInfty (fun _ ↦ 0) 1 :=
  not_hasNontangentialLimit_zero_one
lemma HasAngularLimitUHPInfty.congr_upperHalfPlaneSet {f g : ℂ → ℂ} {L : ℂ}
    (hfg : EqOn f g upperHalfPlaneSet) (hf : HasAngularLimitUHPInfty f L) :
    HasAngularLimitUHPInfty g L :=
  hasNontangentialLimit_congr_unitDisc
    (fun _ hz ↦ hfg (cayleyDiscToUHP_mem_upperHalfPlaneSet hz)) hf
lemma HasAngularLimitUHPInfty.add {f g : ℂ → ℂ} {L₁ L₂ : ℂ} (hf : HasAngularLimitUHPInfty f L₁)
    (hg : HasAngularLimitUHPInfty g L₂) : HasAngularLimitUHPInfty (fun w ↦ f w + g w) (L₁ + L₂) :=
  hasNontangentialLimit_add hf hg
lemma HasAngularLimitUHPInfty.sub {f g : ℂ → ℂ} {L₁ L₂ : ℂ} (hf : HasAngularLimitUHPInfty f L₁)
    (hg : HasAngularLimitUHPInfty g L₂) : HasAngularLimitUHPInfty (fun w ↦ f w - g w) (L₁ - L₂) :=
  hasNontangentialLimit_sub hf hg
lemma HasAngularLimitUHPInfty.mul {f g : ℂ → ℂ} {L₁ L₂ : ℂ} (hf : HasAngularLimitUHPInfty f L₁)
    (hg : HasAngularLimitUHPInfty g L₂) : HasAngularLimitUHPInfty (fun w ↦ f w * g w) (L₁ * L₂) :=
  hasNontangentialLimit_mul hf hg
lemma HasAngularLimitUHPInfty.div {f g : ℂ → ℂ} {L₁ L₂ : ℂ} (hf : HasAngularLimitUHPInfty f L₁)
    (hg : HasAngularLimitUHPInfty g L₂) (hL₂ : L₂ ≠ 0) :
    HasAngularLimitUHPInfty (fun w ↦ f w / g w) (L₁ / L₂) := hasNontangentialLimit_div hf hg hL₂
lemma HasAngularLimitUHPInfty.const_mul (c : ℂ) {f : ℂ → ℂ} {L : ℂ}
    (hf : HasAngularLimitUHPInfty f L) : HasAngularLimitUHPInfty (fun w ↦ c * f w) (c * L) :=
  hasNontangentialLimit_const_mul c hf
lemma HasAngularLimitUHPInfty.comp_tendsto {h f : ℂ → ℂ} {b L : ℂ} (hh : Tendsto h (𝓝 b) (𝓝 L))
    (hf : HasAngularLimitUHPInfty f b) : HasAngularLimitUHPInfty (h ∘ f) L :=
  hasNontangentialLimit_comp_tendsto (h := h) (f := f ∘ cayleyDiscToUHP) hh hf
/-- `g` has **angular limit `∞`** at `∞` if `g ∘ cayleyDiscToUHP → cobounded ℂ` in Stolz cones. -/
@[expose] def HasAngularLimitUHPInftyTop (g : ℂ → ℂ) : Prop :=
  ∀ M > 1, Tendsto (g ∘ cayleyDiscToUHP) (𝓝[stolzRegion 1 M] 1) (cobounded ℂ)
theorem hasAngularLimitUHPInftyTop_id : HasAngularLimitUHPInftyTop id := fun _ _ ↦
  TauCeti.tendsto_I_mul_one_add_div_one_sub_nhdsNE_one.mono_left (nhdsWithin_mono 1 fun _ hz ↦
    sub_ne_zero.mp (sub_ne_zero_of_mem_unitDisc (mem_stolzRegion_iff.mp hz).1 norm_one))
theorem not_hasAngularLimitUHPInftyTop_zero : ¬ HasAngularLimitUHPInftyTop (fun _ ↦ 0) := fun h ↦ by
  have h2 := (tendsto_norm_atTop_iff_cobounded.mpr (h 2 one_lt_two)).eventually_ge_atTop 1
  have hne := stolzRegion_nhdsWithin_neBot norm_one one_lt_two
  obtain ⟨_, hz⟩ := h2.exists; norm_num at hz
/-- Sector characterization of `HasAngularLimitUHPInftyTop`. -/
theorem hasAngularLimitUHPInftyTop_iff_sector {g : ℂ → ℂ} : HasAngularLimitUHPInftyTop g ↔
    ∀ K > 1, Tendsto g (cobounded ℂ ⊓ 𝓟 {w ∈ upperHalfPlaneSet | ‖w‖ ≤ K * w.im})
      (cobounded ℂ) :=
  tendsto_cayley_sector_iff
/-- Equivalence between `HasAngularLimitUHPInftyTop g` and `HasAngularLimitUHPInfty (g ·)⁻¹ 0`. -/
theorem hasAngularLimitUHPInftyTop_iff_inv {g : ℂ → ℂ} (hg_ne : ∀ w ∈ upperHalfPlaneSet, g w ≠ 0) :
    HasAngularLimitUHPInftyTop g ↔ HasAngularLimitUHPInfty (fun w ↦ (g w)⁻¹) 0 := by
  refine ⟨fun hg ↦ hnl_mpr fun M hM ↦ tendsto_inv₀_cobounded.comp (hg M hM), fun hg_inv M hM ↦ ?_⟩
  refine (tendsto_inv₀_nhdsNE_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hnl_mp hg_inv hM,
    eventually_nhdsWithin_of_forall fun z hz ↦ inv_ne_zero (hg_ne _
      (cayleyDiscToUHP_mem_upperHalfPlaneSet (mem_stolzRegion_iff.mp hz).1))⟩)).congr
    fun z ↦ inv_inv (g (cayleyDiscToUHP z))
theorem hasAngularLimitUHPInftyTop_iff_inv_of_mapsTo {g : ℂ → ℂ}
    (hg : MapsTo g upperHalfPlaneSet upperHalfPlaneSet) :
    HasAngularLimitUHPInftyTop g ↔ HasAngularLimitUHPInfty (fun w ↦ (g w)⁻¹) 0 :=
  hasAngularLimitUHPInftyTop_iff_inv fun _ hw h0 ↦
    (mem_upperHalfPlaneSet_iff.mp (hg hw)).ne' (congrArg Complex.im h0)
/-- Equivalence of `HasAngularLimitUHPInftyTop g` with `HasNontangentialLimit (C⁻¹ ∘ g ∘ C) 1 1`. -/
theorem hasAngularLimitUHPInftyTop_iff_cayley {g : ℂ → ℂ}
    (hg_ne : ∀ w ∈ upperHalfPlaneSet, g w + I ≠ 0) : HasAngularLimitUHPInftyTop g ↔
    HasNontangentialLimit (cayleyUHPToDisc ∘ g ∘ cayleyDiscToUHP) 1 1 := by
  refine ⟨fun hg ↦ hnl_mpr fun M hM ↦
      TauCeti.tendsto_sub_I_div_add_I_cobounded.comp (hg M hM), fun hlim M hM ↦ ?_⟩
  have hw : ∀ z ∈ stolzRegion 1 M, g (cayleyDiscToUHP z) + I ≠ 0 :=
    fun z hz ↦ hg_ne _ (cayleyDiscToUHP_mem_upperHalfPlaneSet (mem_stolzRegion_iff.mp hz).1)
  exact (TauCeti.tendsto_I_mul_one_add_div_one_sub_nhdsNE_one.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hnl_mp hlim hM, eventually_nhdsWithin_of_forall fun z hz ↦
      cayleyUHPToDisc_ne_one (hw z hz)⟩)).congr'
    (eventually_nhdsWithin_of_forall fun z hz ↦ cayleyDiscToUHP_cayleyUHPToDisc (hw z hz))

end CayleyAndUHPInfty

/-! ### Section 3: Higher-Order Angular Classes `C_A^p(σ)` and `C_A^∞(σ)` -/
section AngularClassesDisc

/-- `f` admits an angular Taylor expansion of order `p` at `σ` with derivative vector `a`. -/
@[expose] def HasAngularTaylorAt (f : ℂ → ℂ) (σ : ℂ) (p : ℕ) (a : Fin p → ℂ) : Prop :=
  ‖σ‖ = 1 ∧ ∃ γ : ℂ → ℂ, DifferentiableOn ℂ γ unitDisc ∧
    HasNontangentialLimit (fun z ↦ γ z / (z - σ) ^ p) σ 0 ∧ ∀ z ∈ unitDisc,
      f z = σ + ∑ k : Fin p, (a k / ((k.1 + 1).factorial : ℂ)) * (z - σ) ^ (k.1 + 1) + γ z
lemma HasAngularTaylorAt.norm_eq_one {f : ℂ → ℂ} {σ : ℂ} {p : ℕ} {a : Fin p → ℂ}
    (h : HasAngularTaylorAt f σ p a) : ‖σ‖ = 1 := h.1
lemma HasAngularTaylorAt.differentiableOn {f : ℂ → ℂ} {σ : ℂ} {p : ℕ} {a : Fin p → ℂ}
    (h : HasAngularTaylorAt f σ p a) : DifferentiableOn ℂ f unitDisc :=
  let ⟨_, _, hγ, _, heq⟩ := h
  ((differentiableOn_const σ).add (DifferentiableOn.fun_sum fun k _ ↦ (differentiableOn_const _).mul
    (diffOn_sub_pow σ (k.1 + 1)))).add hγ |>.congr fun z hz ↦ heq z hz
lemma HasAngularTaylorAt.congr_unitDisc {f g : ℂ → ℂ} {σ : ℂ} {p : ℕ} {a : Fin p → ℂ}
    (hfg : EqOn f g unitDisc) (h : HasAngularTaylorAt f σ p a) : HasAngularTaylorAt g σ p a :=
  let ⟨hσ, γ, hγd, hγl, heq⟩ := h; ⟨hσ, γ, hγd, hγl, fun z hz ↦ (hfg hz).symm.trans (heq z hz)⟩

private lemma hasAngularTaylorAt_pred {f : ℂ → ℂ} {σ : ℂ} {m : ℕ} {a : Fin (m + 1) → ℂ}
    (h : HasAngularTaylorAt f σ (m + 1) a) : HasAngularTaylorAt f σ m (fun k ↦ a k.castSucc) := by
  obtain ⟨hσ, γ, hγd, hγl, heq⟩ := h; let c : ℂ := a (Fin.last m) / ((m + 1).factorial : ℂ)
  refine ⟨hσ, fun z ↦ c * (z - σ) ^ (m + 1) + γ z,
    ((differentiableOn_const c).mul (diffOn_sub_pow σ (m + 1))).add hγd, ?_, fun z hz ↦ by
      rw [heq z hz, Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
      dsimp only [c]; ring⟩
  have h0 : HasNontangentialLimit (fun z ↦ c * (z - σ) + γ z / (z - σ) ^ (m + 1) * (z - σ))
      σ 0 := by
    simpa only [sub_self, mul_zero, add_zero] using hasNontangentialLimit_add
      (hasNontangentialLimit_const_mul c (hasNontangentialLimit_sub_const σ σ))
      (hasNontangentialLimit_mul hγl (hasNontangentialLimit_sub_const σ σ))
  refine hasNontangentialLimit_congr_unitDisc (fun z hz ↦ ?_) h0
  have hne := sub_ne_zero_of_mem_unitDisc hz hσ; dsimp only; rw [pow_succ]; field_simp [hne]
/-- Monotonicity of `HasAngularTaylorAt` under order truncation `q ≤ p`. -/
theorem HasAngularTaylorAt.mono {f : ℂ → ℂ} {σ : ℂ} {q p : ℕ} {a : Fin p → ℂ}
    (hqp : q ≤ p) (h : HasAngularTaylorAt f σ p a) :
    HasAngularTaylorAt f σ q (fun k ↦ a ⟨k.1, lt_of_lt_of_le k.2 hqp⟩) := by
  induction p with
  | zero => obtain rfl := Nat.le_zero.mp hqp; exact h
  | succ _ ih =>
    rcases hqp.eq_or_lt with rfl | hlt
    · exact h
    · exact ih (Nat.lt_succ_iff.mp hlt) (hasAngularTaylorAt_pred h)
theorem HasAngularTaylorAt.hasNontangentialLimit {f : ℂ → ℂ} {σ : ℂ} {p : ℕ} {a : Fin p → ℂ}
    (h : HasAngularTaylorAt f σ p a) : HasNontangentialLimit f σ σ := by
  obtain ⟨_, γ, _, hγ_lim, heq⟩ := h.mono (Nat.zero_le p)
  exact hasNontangentialLimit_congr_unitDisc (fun z hz ↦ (heq z hz).symm)
    (by simpa using hasNontangentialLimit_add (hasNontangentialLimit_const σ σ) hγ_lim)
/-- Divided-difference nontangential limit extracting the `j`-th angular Taylor coefficient. -/
theorem HasAngularTaylorAt.tendsto_remainder_div {f : ℂ → ℂ} {σ : ℂ} {p : ℕ} {a : Fin p → ℂ}
    (h : HasAngularTaylorAt f σ p a) (j : Fin p) :
    HasNontangentialLimit (fun z ↦ (f z - σ - ∑ k : Fin j.1,
        (a ⟨k.1, lt_trans k.2 j.2⟩ / ((k.1 + 1).factorial : ℂ)) * (z - σ) ^ (k.1 + 1)) /
        (z - σ) ^ (j.1 + 1)) σ (a j / ((j.1 + 1).factorial : ℂ)) := by
  obtain ⟨hσ, γ, _, hγ_lim, heq⟩ := h.mono j.2
  have h0 : HasNontangentialLimit
      (fun z ↦ a j / ((j.1 + 1).factorial : ℂ) + γ z / (z - σ) ^ (j.1 + 1))
      σ (a j / ((j.1 + 1).factorial : ℂ)) := by
    simpa only [add_zero] using hasNontangentialLimit_add (hasNontangentialLimit_const _ σ) hγ_lim
  refine hasNontangentialLimit_congr_unitDisc (fun z hz ↦ ?_) h0
  have hne := sub_ne_zero_of_mem_unitDisc hz hσ
  dsimp only at heq ⊢; rw [heq z hz, Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc,
    Fin.val_last, show (⟨j.1, lt_of_lt_of_le (Fin.last j.1).2 j.2⟩ : Fin p) = j from Fin.ext rfl]
  field_simp [hne]; ring
/-- Uniqueness of the angular Taylor coefficient vector `a : Fin p → ℂ`. -/
theorem HasAngularTaylorAt.unique_coeffs {f : ℂ → ℂ} {σ : ℂ} {p : ℕ} {a₁ a₂ : Fin p → ℂ}
    (h₁ : HasAngularTaylorAt f σ p a₁) (h₂ : HasAngularTaylorAt f σ p a₂) : a₁ = a₂ := by
  refine funext fun ⟨j, hj⟩ ↦ ?_
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hsum : ∀ z : ℂ, ∑ k : Fin j, (a₁ ⟨k.1, lt_trans k.2 hj⟩ / ((k.1 + 1).factorial : ℂ)) *
        (z - σ) ^ (k.1 + 1) = ∑ k : Fin j, (a₂ ⟨k.1, lt_trans k.2 hj⟩ /
        ((k.1 + 1).factorial : ℂ)) * (z - σ) ^ (k.1 + 1) :=
      fun z ↦ Finset.sum_congr rfl fun k _ ↦ by rw [ih k.1 k.2 (lt_trans k.2 hj)]
    have hl₁ := h₁.tendsto_remainder_div ⟨j, hj⟩; have hl₂ := h₂.tendsto_remainder_div ⟨j, hj⟩
    simp_rw [hsum] at hl₁
    simpa [div_eq_mul_inv, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)] using
      congrArg (· * ((j + 1).factorial : ℂ)) (hasNontangentialLimit_eq h₁.norm_eq_one hl₁ hl₂)
/-- `f` belongs to `C_A^p(σ)` if it admits an angular Taylor expansion of order `p` at `σ`. -/
@[expose] def InAngularClass (f : ℂ → ℂ) (σ : ℂ) (p : ℕ) : Prop :=
  ∃ a : Fin p → ℂ, HasAngularTaylorAt f σ p a
lemma InAngularClass.mono {f : ℂ → ℂ} {σ : ℂ} {q p : ℕ} (hqp : q ≤ p) (h : InAngularClass f σ p) :
    InAngularClass f σ q := let ⟨_, ha⟩ := h; ⟨_, ha.mono hqp⟩
lemma InAngularClass.differentiableOn {f : ℂ → ℂ} {σ : ℂ} {p : ℕ} (h : InAngularClass f σ p) :
    DifferentiableOn ℂ f unitDisc := let ⟨_, ha⟩ := h; ha.differentiableOn
lemma InAngularClass.hasNontangentialLimit {f : ℂ → ℂ} {σ : ℂ} {p : ℕ} (h : InAngularClass f σ p) :
    HasNontangentialLimit f σ σ := let ⟨_, ha⟩ := h; ha.hasNontangentialLimit
/-- The `k`-th order angular derivative `φ^{(k)}_A(σ)` for `k ≥ 1` (`0` otherwise). -/
@[expose] def angularTaylorCoeff (f : ℂ → ℂ) (σ : ℂ) (k : ℕ) : ℂ := by
  classical
  exact if hk : 0 < k then
    if h : InAngularClass f σ k then Classical.choose h ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
    else 0 else 0
@[simp] lemma angularTaylorCoeff_zero (f : ℂ → ℂ) (σ : ℂ) : angularTaylorCoeff f σ 0 = 0 := by
  classical
  simp [angularTaylorCoeff]
lemma HasAngularTaylorAt.angularTaylorCoeff_eq {f : ℂ → ℂ} {σ : ℂ} {p : ℕ} {a : Fin p → ℂ}
    (h : HasAngularTaylorAt f σ p a) (k : Fin p) : angularTaylorCoeff f σ (k.1 + 1) = a k := by
  classical
  have hin : InAngularClass f σ (k.1 + 1) := ⟨_, h.mono (Nat.succ_le_of_lt k.2)⟩
  simp only [angularTaylorCoeff, Nat.succ_pos, ↓reduceDIte, hin, Nat.add_sub_cancel]
  exact congrFun ((Classical.choose_spec hin).unique_coeffs (h.mono (Nat.succ_le_of_lt k.2)))
    ⟨k.1, Nat.lt_succ_self k.1⟩
lemma hasAngularTaylorAt_angularTaylorCoeff {f : ℂ → ℂ} {σ : ℂ} {p : ℕ} (h : InAngularClass f σ p) :
    HasAngularTaylorAt f σ p (fun k ↦ angularTaylorCoeff f σ (k.1 + 1)) := by
  obtain ⟨a, ha⟩ := h
  rwa [show (fun k : Fin p ↦ angularTaylorCoeff f σ (k.1 + 1)) = a from
    funext fun k ↦ ha.angularTaylorCoeff_eq k]
/-- `f` belongs to `C_A^∞(σ)` if it belongs to `C_A^p(σ)` for all `p : ℕ`. -/
@[expose] def InAngularClassInfty (f : ℂ → ℂ) (σ : ℂ) : Prop := ∀ p : ℕ, InAngularClass f σ p
theorem hasAngularTaylorAt_zero_iff {f : ℂ → ℂ} {σ : ℂ} : HasAngularTaylorAt f σ 0 ![] ↔
    ‖σ‖ = 1 ∧ DifferentiableOn ℂ f unitDisc ∧ HasNontangentialLimit f σ σ :=
  ⟨fun h ↦ ⟨h.norm_eq_one, h.differentiableOn, h.hasNontangentialLimit⟩,
   fun ⟨hσ, hfd, hfl⟩ ↦ ⟨hσ, fun z ↦ f z - σ, hfd.sub (differentiableOn_const σ),
     by simpa using hasNontangentialLimit_sub hfl (hasNontangentialLimit_const σ σ),
     fun _ _ ↦ by simp⟩⟩
theorem hasAngularTaylorAt_one_iff {f : ℂ → ℂ} {σ : ℂ} {a : Fin 1 → ℂ} :
    HasAngularTaylorAt f σ 1 a ↔ DifferentiableOn ℂ f unitDisc ∧ HasAngularDerivAt f σ σ (a 0) := by
  refine ⟨fun h ↦ ⟨h.differentiableOn, hasAngularDerivAt_iff.mpr ⟨h.norm_eq_one, h.norm_eq_one,
      ?_⟩⟩, fun ⟨hf_diff, hang⟩ ↦ ?_⟩
  · have hlim := h.tendsto_remainder_div 0
    simp only [Fin.val_zero, Fin.sum_univ_zero, sub_zero, zero_add, Nat.factorial_one,
      Nat.cast_one, div_one, pow_one] at hlim
    rwa [show (fun z ↦ (f z - σ) / (z - σ)) = fun z ↦ (σ - f z) / (σ - z) from
      funext fun z ↦ by rw [← neg_sub σ (f z), ← neg_sub σ z, neg_div_neg_eq]] at hlim
  · obtain ⟨hσ, -, hderiv⟩ := hasAngularDerivAt_iff.mp hang
    refine ⟨hσ, fun z ↦ f z - σ - a 0 * (z - σ), (hf_diff.sub (differentiableOn_const σ)).sub
      ((differentiableOn_const (a 0)).mul (differentiableOn_id.sub (differentiableOn_const σ))),
      ?_, fun _ _ ↦ by simp⟩
    have h0 : HasNontangentialLimit (fun z ↦ (σ - f z) / (σ - z) - a 0) σ 0 := by
      simpa only [sub_self] using
        hasNontangentialLimit_sub hderiv (hasNontangentialLimit_const (a 0) σ)
    refine hasNontangentialLimit_congr_unitDisc (fun z hz ↦ ?_) h0
    have hne := sub_ne_zero_of_mem_unitDisc hz hσ
    have hne' : σ - z ≠ 0 := fun e ↦ hne (by linear_combination -e)
    dsimp only; rw [pow_one]; field_simp [hne, hne']; ring
theorem hasAngularTaylorAt_one_iff_of_differentiableOn {f : ℂ → ℂ} {σ : ℂ} {a : Fin 1 → ℂ}
    (hf : DifferentiableOn ℂ f unitDisc) :
    HasAngularTaylorAt f σ 1 a ↔ HasNontangentialLimit f σ σ ∧ HasAngularDerivAt f σ σ (a 0) := by
  rw [hasAngularTaylorAt_one_iff]
  exact ⟨fun ⟨_, hang⟩ ↦ ⟨hang.hasNontangentialLimit, hang⟩, fun ⟨_, hang⟩ ↦ ⟨hf, hang⟩⟩
private lemma hasAngularTaylorAt_iff_id_add_top {f : ℂ → ℂ} {σ c : ℂ} {p : ℕ}
    (hσ : ‖σ‖ = 1) (hf : DifferentiableOn ℂ f unitDisc) {a : Fin p → ℂ}
    (ha : ∀ z : ℂ, σ + ∑ k : Fin p, (a k / ((k.1 + 1).factorial : ℂ)) * (z - σ) ^ (k.1 + 1) =
      z + (c / (p.factorial : ℂ)) * (z - σ) ^ p) :
    HasAngularTaylorAt f σ p a ↔
      HasNontangentialLimit (fun z ↦ (p.factorial : ℂ) * (f z - z) / (z - σ) ^ p) σ c := by
  have hfac : (p.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  refine ⟨fun ⟨_, γ, _, hγ, heq⟩ ↦ ?_, fun hlim ↦ ?_⟩
  · have h0 : HasNontangentialLimit (fun z ↦ c + (p.factorial : ℂ) * (γ z / (z - σ) ^ p)) σ c := by
      simpa only [mul_zero, add_zero] using hasNontangentialLimit_add
        (hasNontangentialLimit_const c σ) (hasNontangentialLimit_const_mul (p.factorial : ℂ) hγ)
    refine hasNontangentialLimit_congr_unitDisc (fun z hz ↦ ?_) h0
    have hne := sub_ne_zero_of_mem_unitDisc hz hσ; rw [heq z hz, ha z]; field_simp [hne, hfac]; ring
  · let γ : ℂ → ℂ := fun z ↦ f z - z - (c / (p.factorial : ℂ)) * (z - σ) ^ p
    refine ⟨hσ, γ, (hf.sub differentiableOn_id).sub ((differentiableOn_const _).mul
      (diffOn_sub_pow σ p)), ?_, fun z _ ↦ by dsimp only [γ]; rw [ha z]; ring⟩
    have h0 : HasNontangentialLimit (fun z ↦ (p.factorial : ℂ)⁻¹ *
        ((p.factorial : ℂ) * (f z - z) / (z - σ) ^ p - c)) σ 0 := by
      simpa only [sub_self, mul_zero] using hasNontangentialLimit_const_mul (p.factorial : ℂ)⁻¹
        (hasNontangentialLimit_sub hlim (hasNontangentialLimit_const c σ))
    refine hasNontangentialLimit_congr_unitDisc (fun z hz ↦ ?_) h0
    have hne := sub_ne_zero_of_mem_unitDisc hz hσ; dsimp only [γ]; field_simp [hne, hfac]
theorem hasAngularTaylorAt_two_iff_a1_one {f : ℂ → ℂ} {σ a₂ : ℂ}
    (hσ : ‖σ‖ = 1) (hf : DifferentiableOn ℂ f unitDisc) :
    HasAngularTaylorAt f σ 2 ![1, a₂] ↔
      HasNontangentialLimit (fun z ↦ 2 * (f z - z) / (z - σ) ^ 2) σ a₂ := by
  simpa [Nat.factorial_two] using hasAngularTaylorAt_iff_id_add_top (p := 2) hσ hf fun z ↦ by
    rw [Fin.sum_univ_two]; simp [Nat.factorial_two]; ring
theorem hasAngularTaylorAt_three_iff_a1_one_a2_zero {f : ℂ → ℂ} {σ a₃ : ℂ}
    (hσ : ‖σ‖ = 1) (hf : DifferentiableOn ℂ f unitDisc) :
    HasAngularTaylorAt f σ 3 ![1, 0, a₃] ↔
      HasNontangentialLimit (fun z ↦ 6 * (f z - z) / (z - σ) ^ 3) σ a₃ := by
  simpa [show (Nat.factorial 3 : ℂ) = 6 by norm_num [Nat.factorial_succ]] using
    hasAngularTaylorAt_iff_id_add_top (p := 3) hσ hf fun z ↦ by
      rw [Fin.sum_univ_three]; simp [Nat.factorial_two, show Nat.factorial 3 = 6 by decide]; ring
theorem hasAngularTaylorAt_id {σ : ℂ} (hσ : ‖σ‖ = 1) (p : ℕ) :
    HasAngularTaylorAt id σ p (fun k ↦ if k.1 = 0 then 1 else 0) := by
  cases p with
  | zero => exact ⟨hσ, fun z ↦ z - σ, differentiableOn_id.sub (differentiableOn_const σ),
      by simpa using hasNontangentialLimit_sub_const σ σ, fun _ _ ↦ by simp⟩
  | succ m => exact ⟨hσ, fun _ ↦ 0, differentiableOn_const 0,
      by simpa using hasNontangentialLimit_const 0 σ, fun z _ ↦ by rw [Fin.sum_univ_succ]; simp⟩
theorem inAngularClassInfty_id {σ : ℂ} (hσ : ‖σ‖ = 1) : InAngularClassInfty id σ :=
  fun p ↦ ⟨_, hasAngularTaylorAt_id hσ p⟩
theorem not_inAngularClass_zero (p : ℕ) : ¬ InAngularClass (fun _ ↦ 0) 1 p := fun h ↦
  not_hasNontangentialLimit_zero_one h.hasNontangentialLimit

end AngularClassesDisc

/-! ### Section 4: Angular Classes at `∞` (`C_A^p(∞)`) and Periodic Perturbations -/
section AngularClassesUHPInfty

/-- A holomorphic map `g` on `ℍ` belongs to `C_A^p(∞)` if `anglim_{w→∞} g w = ∞` and
`cayleyUHPToDisc ∘ g ∘ cayleyDiscToUHP ∈ C_A^p(1)`. -/
@[expose] def InAngularClassUHPInfty (g : ℂ → ℂ) (p : ℕ) : Prop :=
  DifferentiableOn ℂ g upperHalfPlaneSet ∧ HasAngularLimitUHPInftyTop g ∧
    InAngularClass (cayleyUHPToDisc ∘ g ∘ cayleyDiscToUHP) 1 p
lemma InAngularClassUHPInfty.mono {g : ℂ → ℂ} {q p : ℕ} (hqp : q ≤ p)
    (h : InAngularClassUHPInfty g p) : InAngularClassUHPInfty g q := ⟨h.1, h.2.1, h.2.2.mono hqp⟩
/-- `g` belongs to `C_A^∞(∞)` if `g ∈ C_A^p(∞)` for all `p : ℕ`. -/
@[expose] def InAngularClassInftyUHPInfty (g : ℂ → ℂ) : Prop := ∀ p : ℕ, InAngularClassUHPInfty g p
theorem inAngularClassInftyUHPInfty_id : InAngularClassInftyUHPInfty id := fun p ↦
  ⟨differentiableOn_id, hasAngularLimitUHPInftyTop_id,
    let ⟨a, ha⟩ := inAngularClassInfty_id norm_one p
    ⟨a, ha.congr_unitDisc fun _ hz ↦ (cayleyUHPToDisc_cayleyDiscToUHP
      (sub_ne_zero.mp (sub_ne_zero_of_mem_unitDisc hz norm_one))).symm⟩⟩
theorem not_inAngularClassUHPInfty_zero (p : ℕ) : ¬ InAngularClassUHPInfty (fun _ ↦ 0) p :=
  fun h ↦ not_hasAngularLimitUHPInftyTop_zero h.2.1

private lemma diffOn_periodic {F g : ℂ → ℂ} (hF : DifferentiableOn ℂ F unitDisc)
    (hg : ∀ w ∈ upperHalfPlaneSet, g w = w + F (expTwoPiI w)) :
    DifferentiableOn ℂ g upperHalfPlaneSet :=
  (differentiableOn_id.add (hF.comp differentiable_expTwoPiI.differentiableOn
    fun _ hw ↦ expTwoPiI_mem_unitDisc_iff.mpr hw)).congr hg
private lemma norm_sub_zero_le_of_differentiableOn_unitDisc {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F unitDisc) :
    ∃ r > 0, ∀ ζ : ℂ, ‖ζ‖ < r → ‖F ζ - F 0‖ ≤ (‖deriv F 0‖ + 1) * ‖ζ‖ := by
  have hslope : Tendsto (fun ζ : ℂ ↦ ‖(F ζ - F 0) / ζ‖) (𝓝[≠] 0) (𝓝 ‖deriv F 0‖) :=
    (hasDerivAt_iff_tendsto_slope.mp (hF.differentiableAt
      (isOpen_unitDisc.mem_nhds zero_mem_unitDisc)).hasDerivAt).norm.congr fun _ ↦ by
      simp [slope, sub_zero, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul]
  obtain ⟨r, hr, hspec⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hslope.eventually (Iio_mem_nhds (lt_add_one ‖deriv F 0‖))))
  refine ⟨r, hr, fun ζ hζ ↦ if h0 : ζ = 0 then by simp [h0] else ?_⟩
  have hlt := hspec (by simpa [Metric.mem_ball, dist_zero_right] using hζ) h0
  rw [norm_div, div_lt_iff₀ (norm_pos_iff.mpr h0)] at hlt; exact hlt.le
private lemma norm_expTwoPiI_cayleyDiscToUHP_le {M : ℝ} (hM : 1 < M) (m : ℕ) {z : ℂ}
    (hz : z ∈ stolzRegion 1 M) : ‖expTwoPiI (cayleyDiscToUHP z)‖ ≤
      ((m + 1).factorial : ℝ) * (M / (2 * Real.pi)) ^ (m + 1) * ‖1 - z‖ ^ (m + 1) := by
  have hb := (mem_stolzRegion_iff.mp hz).1
  have h1z : 0 < ‖1 - z‖ := norm_pos_iff.mpr (one_sub_ne_zero_of_mem_unitDisc hb)
  let x : ℝ := 2 * Real.pi * (cayleyDiscToUHP z).im
  have hx : 0 < x := mul_pos (by positivity) (cayleyDiscToUHP_mem_upperHalfPlaneSet hb)
  have hexp : Real.exp (-x) ≤ ((m + 1).factorial : ℝ) / x ^ (m + 1) := by
    have hpow := Real.pow_div_factorial_le_exp x hx.le (m + 1)
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos x) (pow_pos hx (m + 1)),
      div_le_iff₀ (by positivity : (0 : ℝ) < ((m + 1).factorial : ℝ))] at *; linarith
  have hx_gt : 2 * Real.pi / (M * ‖1 - z‖) ≤ x := (mul_le_mul_of_nonneg_left
    (inv_mul_lt_im_cayleyDiscToUHP (by linarith) hz).le (by positivity)).trans_eq' (by ring)
  rw [norm_expTwoPiI]; refine hexp.trans ((div_le_div_of_nonneg_left (by positivity)
    (by positivity) (pow_le_pow_left₀ (by positivity) hx_gt (m + 1))).trans_eq ?_)
  rw [div_pow, div_div_eq_mul_div, mul_pow, mul_div_assoc, div_pow, mul_div_assoc']; ring
private lemma tendsto_expTwoPiI_cayleyDiscToUHP_zero {M : ℝ} (hM : 1 < M) :
    Tendsto (fun z ↦ expTwoPiI (cayleyDiscToUHP z)) (𝓝[stolzRegion 1 M] 1) (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero' (Eventually.of_forall fun _ ↦
    norm_nonneg _) (eventually_nhdsWithin_of_forall fun _ hz ↦
      norm_expTwoPiI_cayleyDiscToUHP_le hM 0 hz) <| by
    simpa using ((((tendsto_const_nhds (x := (1 : ℂ))).sub
      (tendsto_stolz_id (ω := 1) (M := M))).norm).const_mul (M / (2 * Real.pi))).const_mul (1 : ℝ)
/-- Every power `w^k` times the periodic error `g w - (w + F 0)` vanishes angularly as `w → ∞`. -/
theorem hasAngularLimitUHPInfty_pow_mul_periodic_sub {F g : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F unitDisc)
    (hg : ∀ w ∈ upperHalfPlaneSet, g w = w + F (expTwoPiI w)) (k : ℕ) :
    HasAngularLimitUHPInfty (fun w ↦ w ^ k * (g w - (w + F 0))) 0 := by
  refine hnl_mpr fun M hM ↦ ?_
  obtain ⟨r, hr, hbound⟩ := norm_sub_zero_le_of_differentiableOn_unitDisc hF
  let C : ℝ := 2 ^ k * ((‖deriv F 0‖ + 1) *
    (((k + 1).factorial : ℝ) * (M / (2 * Real.pi)) ^ (k + 1)))
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by simpa using (((tendsto_const_nhds
      (x := (1 : ℂ))).sub (tendsto_stolz_id (ω := 1) (M := M))).norm).const_mul C)
  filter_upwards [self_mem_nhdsWithin, (tendsto_zero_iff_norm_tendsto_zero.mp
    (tendsto_expTwoPiI_cayleyDiscToUHP_zero hM)).eventually (Iio_mem_nhds hr)] with z hz hζ
  have hb := (mem_stolzRegion_iff.mp hz).1
  have h1z : 0 < ‖1 - z‖ := norm_pos_iff.mpr (one_sub_ne_zero_of_mem_unitDisc hb)
  dsimp only [Function.comp_apply]; rw [hg _ (cayleyDiscToUHP_mem_upperHalfPlaneSet hb),
    show cayleyDiscToUHP z + F (expTwoPiI (cayleyDiscToUHP z)) - (cayleyDiscToUHP z + F 0) =
      F (expTwoPiI (cayleyDiscToUHP z)) - F 0 by ring, norm_mul, norm_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_cayleyDiscToUHP_le hb) k)
    ((hbound _ hζ).trans (mul_le_mul_of_nonneg_left (norm_expTwoPiI_cayleyDiscToUHP_le hM k hz)
      (by positivity))) (norm_nonneg _) (by positivity)).trans_eq ?_
  dsimp only [C]; rw [div_pow, div_pow, pow_succ]; field_simp [h1z.ne', Real.pi_ne_zero]; ring
private lemma hasAngularLimitUHPInfty_sub_id_of_periodic {F g : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F unitDisc)
    (hg : ∀ w ∈ upperHalfPlaneSet, g w = w + F (expTwoPiI w)) :
    HasAngularLimitUHPInfty (fun w ↦ g w - w) (F 0) := by
  simpa using ((hasAngularLimitUHPInfty_pow_mul_periodic_sub hF hg 0).add
    (hasAngularLimitUHPInfty_const (F 0))).congr_upperHalfPlaneSet (fun w _ ↦ by simp; ring)
/-- Periodic perturbation `g w = w + F (expTwoPiI w)` has angular limit `∞` at `∞`. -/
theorem hasAngularLimitUHPInftyTop_of_periodic {F g : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F unitDisc)
    (hg : ∀ w ∈ upperHalfPlaneSet, g w = w + F (expTwoPiI w)) : HasAngularLimitUHPInftyTop g := by
  have hdiff := hasAngularLimitUHPInfty_sub_id_of_periodic hF hg; intro M hM
  rw [← tendsto_norm_atTop_iff_cobounded, Filter.tendsto_atTop]; intro B
  filter_upwards [(tendsto_norm_atTop_iff_cobounded.mpr
      (hasAngularLimitUHPInftyTop_id M hM)).eventually_ge_atTop (B + ‖F 0‖ + 1),
    ((hnl_mp hdiff hM).norm).eventually (Iio_mem_nhds (lt_add_one ‖F 0‖))] with z hz1 hz2
  have htri : ‖cayleyDiscToUHP z‖ ≤ ‖g (cayleyDiscToUHP z)‖ +
      ‖g (cayleyDiscToUHP z) - cayleyDiscToUHP z‖ := by
    simpa [sub_sub_cancel] using norm_sub_le (g (cayleyDiscToUHP z))
      (g (cayleyDiscToUHP z) - cayleyDiscToUHP z)
  dsimp only [Function.comp_apply, id_eq] at hz1 hz2 ⊢; linarith
/-- Periodic perturbation `g w = w + F (expTwoPiI w)` satisfies `anglim_{w → ∞} g w / w = 1`. -/
theorem hasAngularLimitUHPInfty_div_id_of_periodic {F g : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F unitDisc)
    (hg : ∀ w ∈ upperHalfPlaneSet, g w = w + F (expTwoPiI w)) :
    HasAngularLimitUHPInfty (fun w ↦ g w / w) 1 := by
  have hinv : HasAngularLimitUHPInfty (fun w ↦ w⁻¹) 0 := (hasAngularLimitUHPInftyTop_iff_inv
    fun w hw h0 ↦ (mem_upperHalfPlaneSet_iff.mp hw).ne' (congrArg Complex.im h0)).mp
    hasAngularLimitUHPInftyTop_id
  simpa using ((hasAngularLimitUHPInfty_const 1).add
    ((hasAngularLimitUHPInfty_sub_id_of_periodic hF hg).mul hinv)).congr_upperHalfPlaneSet
    fun w hw ↦ by field_simp [show w ≠ 0 from fun h ↦
      (mem_upperHalfPlaneSet_iff.mp hw).ne' (congrArg Complex.im h)]; ring
/-- Exact angular Taylor expansion of `cayleyUHPToDisc ∘ g ∘ cayleyDiscToUHP` at `1`. -/
theorem hasAngularTaylorAt_cayley_of_periodic {F g : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F unitDisc) (hg_maps : MapsTo g upperHalfPlaneSet upperHalfPlaneSet)
    (hg : ∀ w ∈ upperHalfPlaneSet, g w = w + F (expTwoPiI w)) (p : ℕ) :
    HasAngularTaylorAt (cayleyUHPToDisc ∘ g ∘ cayleyDiscToUHP) 1 p
      (fun k ↦ ((k.1 + 1).factorial : ℂ) * (-I / 2 * F 0) ^ k.1) := by
  let α : ℂ := -I / 2 * F 0; let f := cayleyUHPToDisc ∘ g ∘ cayleyDiscToUHP
  let T : ℂ → ℂ := fun z ↦ 1 + ∑ k : Fin p, α ^ k.1 * (z - 1) ^ (k.1 + 1)
  have hf_diff : DifferentiableOn ℂ f unitDisc := differentiableOn_cayleyUHPToDisc.comp
    ((diffOn_periodic hF hg).comp differentiableOn_cayleyDiscToUHP bijOn_cayleyDiscToUHP.mapsTo)
    fun _ hz ↦ hg_maps (bijOn_cayleyDiscToUHP.mapsTo hz)
  have hT_diff : DifferentiableOn ℂ T unitDisc := (differentiableOn_const 1).add
    (DifferentiableOn.fun_sum fun k _ ↦ (differentiableOn_const _).mul (diffOn_sub_pow 1 (k.1 + 1)))
  refine ⟨norm_one, fun z ↦ f z - T z, hf_diff.sub hT_diff, hnl_mpr fun M hM ↦ ?_, fun z _ ↦ ?_⟩
  · obtain ⟨r, hr, hbound⟩ := norm_sub_zero_le_of_differentiableOn_unitDisc hF
    let C₁ : ℝ := ‖deriv F 0‖ + 1; let Rfun : ℂ → ℂ := fun z ↦ 1 + (z - 1) / (1 - α * (z - 1))
    let Kp : ℝ := ((p + 1).factorial : ℝ) * (M / (2 * Real.pi)) ^ (p + 1)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
      simpa using ((tendsto_stolz_id (ω := 1) (M := M)).sub
        (tendsto_const_nhds (x := (1 : ℂ)))).norm.const_mul (2 * ‖α‖ ^ p + 2 * C₁ * Kp))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (1 : ℂ)
        (by positivity : 0 < 1 / (2 * (‖F 0‖ + 2)))), (tendsto_zero_iff_norm_tendsto_zero.mp
      (tendsto_expTwoPiI_cayleyDiscToUHP_zero hM)).eventually (Iio_mem_nhds
        (by positivity : 0 < min r (1 / C₁)))] with z hz hzr hζ
    rw [Metric.mem_ball, dist_eq_norm] at hzr
    have hb := (mem_stolzRegion_iff.mp hz).1
    have hgw_mem := hg_maps (cayleyDiscToUHP_mem_upperHalfPlaneSet hb)
    have hz_ne := sub_ne_zero_of_mem_unitDisc hb norm_one
    have h1z_ne := one_sub_ne_zero_of_mem_unitDisc hb
    have hFz : (‖F 0‖ + 2) * ‖z - 1‖ < 1 / 2 := by
      linarith [(lt_div_iff₀' (by positivity : 0 < 2 * (‖F 0‖ + 2))).mp hzr]
    have hz1_lt : ‖z - 1‖ < 1 := by nlinarith [norm_nonneg (F 0), norm_nonneg (z - 1)]
    set w := cayleyDiscToUHP z; set δ := F (expTwoPiI w) - F 0
    have hδ_le : ‖δ‖ ≤ C₁ * ‖expTwoPiI w‖ := hbound _ (hζ.trans_le (min_le_left _ _))
    have hδ_one : ‖δ‖ ≤ 1 := hδ_le.trans
      ((lt_div_iff₀' (by positivity : 0 < C₁)).mp (hζ.trans_le (min_le_right _ _))).le
    have hden_ge : ∀ u : ℂ, ‖u‖ ≤ ‖F 0‖ + 1 → (1 : ℝ) ≤ ‖2 * I + u * (1 - z)‖ := fun u hu ↦ by
      have : ‖u‖ * ‖1 - z‖ ≤ 1 := by rw [norm_sub_rev]; nlinarith [norm_nonneg (z - 1)]
      have htri := norm_sub_norm_le (2 * I) (-(u * (1 - z)))
      rw [sub_neg_eq_add, norm_neg, show ‖(2 : ℂ) * I‖ = 2 by simp, norm_mul] at htri; linarith
    have hden1_ge := hden_ge (F 0) (by linarith)
    have hden2_ge := hden_ge (F 0 + δ) ((norm_add_le _ _).trans (by linarith))
    have h2Iα : 2 * I + F 0 * (1 - z) = 2 * I * (1 - α * (z - 1)) := by
      dsimp only [α]; linear_combination -F 0 * (z - 1) * Complex.I_mul_I
    have hdenα_ge : (1 / 2 : ℝ) ≤ ‖1 - α * (z - 1)‖ := by
      have h1 := hden1_ge; rw [h2Iα, norm_mul, show ‖(2 : ℂ) * I‖ = 2 by simp] at h1; linarith
    have hden1_ne : 2 * I + F 0 * (1 - z) ≠ 0 := norm_pos_iff.mp (by linarith)
    have hden2_ne : 2 * I + (F 0 + δ) * (1 - z) ≠ 0 := norm_pos_iff.mp (by linarith)
    have hdenα_ne : 1 - α * (z - 1) ≠ 0 := norm_pos_iff.mp (by linarith)
    have hf_sub_R : f z - Rfun z =
        2 * I * (1 - z) ^ 2 * δ / ((2 * I + (F 0 + δ) * (1 - z)) * (2 * I + F 0 * (1 - z))) := by
      have hgw : g w + I = (2 * I + (F 0 + δ) * (1 - z)) / (1 - z) := by
        rw [hg w (cayleyDiscToUHP_mem_upperHalfPlaneSet hb), show w + F (expTwoPiI w) + I =
          (w + I) + (F 0 + δ) by dsimp [δ]; ring, cayleyDiscToUHP_add_I (sub_ne_zero.mp hz_ne)]
        field_simp [h1z_ne]
      have hf1 : f z - 1 = -(2 * I) * (1 - z) / (2 * I + (F 0 + δ) * (1 - z)) := by
        dsimp only [f, Function.comp_apply]; rw [cayleyUHPToDisc_sub_one
          (TauCeti.add_I_ne_zero_of_im_nonneg hgw_mem.le), hgw]; field_simp [h1z_ne, hden2_ne]
      have hR1 : Rfun z - 1 = -(2 * I) * (1 - z) / (2 * I + F 0 * (1 - z)) := by
        dsimp only [Rfun]; rw [add_sub_cancel_left, h2Iα]; field_simp [hdenα_ne, I_ne_zero]; ring
      rw [show f z - Rfun z = (f z - 1) - (Rfun z - 1) by ring, hf1, hR1,
        div_sub_div _ _ hden2_ne hden1_ne]; congr 1; ring
    have hR_sub_T : Rfun z - T z = α ^ p * (z - 1) ^ (p + 1) / (1 - α * (z - 1)) := by
      have hgeom : (∑ k : Fin p, α ^ k.1 * (z - 1) ^ (k.1 + 1)) * (1 - α * (z - 1)) =
          (z - 1) * (1 - (α * (z - 1)) ^ p) := by
        have hsr : ∑ k ∈ Finset.range p, α ^ k * (z - 1) ^ (k + 1) =
            (z - 1) * ∑ k ∈ Finset.range p, (α * (z - 1)) ^ k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
            rw [mul_pow α (z - 1) k, pow_succ]; ring
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ α ^ k * (z - 1) ^ (k + 1)), hsr, mul_assoc,
          show (∑ k ∈ Finset.range p, (α * (z - 1)) ^ k) * (1 - α * (z - 1)) =
            1 - (α * (z - 1)) ^ p by linear_combination -geom_sum_mul (α * (z - 1)) p]
      dsimp only [Rfun, T]; rw [add_sub_add_left_eq_sub, eq_div_iff hdenα_ne, sub_mul,
        div_mul_cancel₀ _ hdenα_ne, hgeom, mul_pow, pow_succ]; ring
    have hnorm1 : ‖(Rfun z - T z) / (z - 1) ^ p‖ ≤ 2 * ‖α‖ ^ p * ‖z - 1‖ := by
      rw [hR_sub_T, div_div, mul_comm (1 - α * (z - 1)) ((z - 1) ^ p), ← div_div,
        show α ^ p * (z - 1) ^ (p + 1) / (z - 1) ^ p = α ^ p * (z - 1) by
          field_simp [hz_ne]; rw [pow_succ]; ring,
        norm_div, norm_mul, norm_pow, div_le_iff₀ (by linarith)]
      linarith [mul_le_mul_of_nonneg_left hdenα_ge (by positivity : 0 ≤ 2 * ‖α‖ ^ p * ‖z - 1‖)]
    have hnorm2 : ‖(f z - Rfun z) / (z - 1) ^ p‖ ≤ 2 * C₁ * Kp * ‖z - 1‖ := by
      rw [hf_sub_R, norm_div, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_I, mul_one, norm_pow, norm_pow, norm_sub_rev 1 z]
      have hδ_p : ‖δ‖ ≤ C₁ * Kp * ‖z - 1‖ ^ (p + 1) := by
        have hle := norm_expTwoPiI_cayleyDiscToUHP_le hM p hz; rw [norm_sub_rev 1 z] at hle
        nlinarith [hδ_le, hle, show (0 : ℝ) ≤ C₁ by positivity]
      have hnum : 2 * ‖z - 1‖ ^ 2 * ‖δ‖ ≤ 2 * C₁ * Kp * ‖z - 1‖ * ‖z - 1‖ ^ p := by
        rw [mul_assoc (2 * C₁ * Kp), show ‖z - 1‖ * ‖z - 1‖ ^ p = ‖z - 1‖ ^ (p + 1) by
          rw [pow_succ]; ring]
        nlinarith [hδ_p, pow_le_one₀ (n := 2) (norm_nonneg _) hz1_lt.le,
          show (0 : ℝ) ≤ C₁ * Kp * ‖z - 1‖ ^ (p + 1) by positivity]
      exact (div_le_div_of_nonneg_right ((div_le_self (by positivity)
        (one_le_mul_of_one_le_of_one_le hden2_ge hden1_ge)).trans hnum)
        (pow_nonneg (norm_nonneg _) p)).trans_eq
        (mul_div_cancel_right₀ _ (pow_ne_zero p (norm_pos_iff.mpr hz_ne).ne'))
    rw [show (f z - T z) / (z - 1) ^ p = (f z - Rfun z) / (z - 1) ^ p + (Rfun z - T z) / (z - 1) ^ p
      by ring]; exact (norm_add_le _ _).trans (by linarith)
  · dsimp only [α, f, T]; rw [Finset.sum_congr rfl fun k _ ↦ by
      rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]]; ring
/-- Any periodic perturbation `g w = w + F (expTwoPiI w)` mapping `ℍ` into itself belongs to
`C_A^∞(∞)`. -/
theorem inAngularClassInftyUHPInfty_of_periodic {F g : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F unitDisc) (hg_maps : MapsTo g upperHalfPlaneSet upperHalfPlaneSet)
    (hg : ∀ w ∈ upperHalfPlaneSet, g w = w + F (expTwoPiI w)) : InAngularClassInftyUHPInfty g :=
  fun p ↦ ⟨diffOn_periodic hF hg, hasAngularLimitUHPInftyTop_of_periodic hF hg,
    _, hasAngularTaylorAt_cayley_of_periodic hF hg_maps hg p⟩
/-- Nontrivial nonlinear example in `C_A^∞(∞)`: `w ↦ w + I + (1 / 10) * expTwoPiI w`. -/
theorem inAngularClassInftyUHPInfty_shift_add_expTwoPiI :
    InAngularClassInftyUHPInfty (fun w : ℂ ↦ w + (I + (1 / 10 : ℂ) * expTwoPiI w)) := by
  refine inAngularClassInftyUHPInfty_of_periodic ((differentiableOn_const I).add
    ((differentiableOn_const _).mul differentiableOn_id)) (fun w hw ↦ ?_) fun _ _ ↦ rfl
  have him : ‖((1 / 10 : ℂ) * expTwoPiI w).im‖ ≤ 1 / 10 := (Complex.abs_im_le_norm _).trans
    (by rw [norm_mul, show ‖(1 / 10 : ℂ)‖ = 1 / 10 by norm_num]; nlinarith
      [mem_unitDisc_iff.mp (expTwoPiI_mem_unitDisc_iff.mpr hw)])
  rw [mem_upperHalfPlaneSet_iff, add_im, add_im, I_im]
  linarith [show 0 < w.im from mem_upperHalfPlaneSet_iff.mp hw, (abs_le.mp him).1]

end AngularClassesUHPInfty
end Papers.arxiv_2311_04134
end
