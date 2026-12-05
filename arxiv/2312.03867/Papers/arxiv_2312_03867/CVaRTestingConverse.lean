module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Monteiro Paes, Ananda Theertha
   Suresh, Alex Beutel, Flavio P. Calmon, Ahmad Beirami, "Multi-Group Fairness Evaluation via
   Conditional Value-at-Risk Testing", arXiv:2312.03867 (v2), https://arxiv.org/abs/2312.03867,
   DOI: https://doi.org/10.1109/JSAIT.2024.3397741. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03867.Definitions
public import PaperLib.InformationTheory.Renyi.Hellinger

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Converse Sample Complexity for CVaR Multi-Group Fairness Testing

Formalization of Section 6 and Appendix D of `arXiv:2312.03867v2`:

1. **Converse hard-instance construction** (`cvarConverseNullPMF`, `cvarConverseAltPMF`,
   `cvarConversePerturbPMF`): explicit `P₀ ∈ nullRegion` and balanced Rademacher families
   `{P_u} ⊂ altRegion · ε` supported on `Y = false`, covering both Statistical Parity and
   Equal Opportunity for all `0 < α ≤ 1 - |𝒢|⁻¹` and `0 < ε ≤ 1 / 4`.
2. **Ingster–Suslina `χ²` mixture bound** (`lem_main_chi_bound_cvar`): exact finite-space
`χ²`-divergence factorization and
   hyperbolic-cosine bound `χ²(𝔼_u[P_u^n] ‖ P₀^n) ≤ exp(128 (1 - α) n² ε⁴ / (α⁴ |𝒢|)) - 1`.
3. **Generalized Le Cam converse** (`two_mul_inf_error_ge_one_sub_half_sqrt_chiSqDiv`,
   `thm_converse_cvar_sample_complexity`, `thm_converse_cvar_sample_complexity_eo`): `n = Ω(α²
   √|𝒢| / ((1 - α)^{1/2} ε²))` lower bound.
4. **Boundary and parameter-range counterexamples**: see
   `Papers.arxiv_2312_03867.CVaRConverseNotes` for the Cauchy–Schwarz bound
   `cvarFairness ≤ 1 / (2 (1 - α))` and boundary/parameter-range counterexamples for
   Section 6 and Appendix D (`ε ≤ α |𝒢|^{1/3} / 4`, `α ≤ 1 - |𝒢|⁻¹`, and unbalanced profiles).
-/

public section

namespace Papers.arxiv_2312_03867

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Finset InformationTheory

section ConverseParameters

/-- Rademacher sign `{+1, -1}` encoded on `Bool`. -/
def signBool (b : Bool) : ℝ := if b then 1 else -1

lemma signBool_def : signBool = fun b ↦ if b then (1 : ℝ) else -1 := by rfl
lemma signBool_apply (b : Bool) : signBool b = if b then 1 else -1 := by rfl
@[simp] lemma signBool_true : signBool true = 1 := by rfl
@[simp] lemma signBool_false : signBool false = -1 := by rfl
@[simp] lemma signBool_sq (b : Bool) : signBool b ^ 2 = 1 := by cases b <;> norm_num
@[simp] lemma abs_signBool (b : Bool) : |signBool b| = 1 := by cases b <;> norm_num

/-- Uniform prior `w_g = |𝒢|⁻¹` over a finite group set `𝒢`. -/
noncomputable def uniformGroupWeights (G : Type*) [Fintype G] : G → ℝ :=
  fun _ ↦ (Fintype.card G : ℝ)⁻¹

lemma uniformGroupWeights_def (G : Type*) [Fintype G] :
    uniformGroupWeights G = fun _ ↦ (Fintype.card G : ℝ)⁻¹ := by rfl

@[simp] lemma uniformGroupWeights_apply {G : Type*} [Fintype G] (g : G) :
    uniformGroupWeights G g = (Fintype.card G : ℝ)⁻¹ := by rfl

lemma isProbDist_uniformGroupWeights (G : Type*) [Fintype G] [Nonempty G] :
    IsProbDist (uniformGroupWeights G) := by
  have hcard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [isProbDist_iff]; exact ⟨fun _ ↦ by simp, by simp [hcard]⟩

/-- Scaling parameter `τ = (1 - α) / α` from `sec:converse_CVAR_apx`. -/
noncomputable def cvarTau (α : ℝ) : ℝ := (1 - α) / α
lemma cvarTau_def (α : ℝ) : cvarTau α = (1 - α) / α := by rfl

/-- Per-group perturbation mass `ε_g = ε / |Q|` for uniform weights (`eq:def_epsilon_g`). -/
noncomputable def cvarEpsGroup {G : Type*} (ε : ℝ) (Q : Finset G) : ℝ := ε / Q.card
lemma cvarEpsGroup_def {G : Type*} (ε : ℝ) (Q : Finset G) : cvarEpsGroup ε Q = ε / Q.card := by rfl

lemma one_le_one_sub_mul_card {G : Type*} [Fintype G] [Nonempty G] {α : ℝ}
    (hα_le : α ≤ 1 - (Fintype.card G : ℝ)⁻¹) : 1 ≤ (1 - α) * Fintype.card G := by
  have hcard_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  calc (1 : ℝ) = (Fintype.card G : ℝ)⁻¹ * Fintype.card G := (inv_mul_cancel₀ hcard_pos.ne').symm
    _ ≤ (1 - α) * Fintype.card G := mul_le_mul_of_nonneg_right (by linarith) hcard_pos.le

lemma exists_cvarSubset_card_eq_floor (G : Type*) [Fintype G] [Nonempty G] {α : ℝ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1 - (Fintype.card G : ℝ)⁻¹) :
    ∃ Q : Finset G, Q.card = ⌊(1 - α) * (Fintype.card G : ℝ)⌋₊ ∧ 1 ≤ Q.card ∧
      (Q.card : ℝ) ≤ (1 - α) * Fintype.card G ∧ (1 - α) * Fintype.card G / 2 ≤ Q.card := by
  have h1 : 1 ≤ (1 - α) * Fintype.card G := one_le_one_sub_mul_card hα_le
  set k : ℕ := ⌊(1 - α) * (Fintype.card G : ℝ)⌋₊
  have hk_pos : 1 ≤ k := Nat.le_floor (by simpa using h1)
  have hk_le_real : (k : ℝ) ≤ (1 - α) * Fintype.card G := Nat.floor_le (zero_le_one.trans h1)
  have hk_le_card : k ≤ Fintype.card G := Nat.cast_le.mp <| hk_le_real.trans <|
    by simpa using mul_le_mul_of_nonneg_right (by linarith : 1 - α ≤ 1) (Nat.cast_nonneg _)
  obtain ⟨Q, -, hQ⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset G)) (by simpa using hk_le_card)
  have hk_real_pos : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
  have hlt := Nat.lt_floor_add_one ((1 - α) * (Fintype.card G : ℝ))
  exact ⟨Q, hQ, hQ ▸ hk_pos, hQ ▸ hk_le_real, hQ ▸ by linarith⟩

lemma cvarPerturb_le_half_inv {G : Type*} [Fintype G] [Nonempty G] {Q : Finset G}
    {α ε : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1) (hε_nonneg : 0 ≤ ε) (hε_le : ε ≤ α / 4)
    (hQ_half : (1 - α) * Fintype.card G / 2 ≤ Q.card) :
    cvarTau α * cvarEpsGroup ε Q ≤ (Fintype.card G : ℝ)⁻¹ / 2 := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα_lt
  have hcard_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  rw [cvarTau_def, cvarEpsGroup_def]
  calc ((1 - α) / α) * (ε / Q.card)
      ≤ ((1 - α) / α) * (ε / ((1 - α) * Fintype.card G / 2)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hε_nonneg (by positivity) hQ_half)
          (div_nonneg h1α.le hα_pos.le)
    _ = (2 * ε / α) * (Fintype.card G : ℝ)⁻¹ := by field_simp [hα_pos.ne', h1α.ne', hcard_pos.ne']
    _ ≤ (1 / 2) * (Fintype.card G : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hα_pos).mpr (by linarith))
          (inv_nonneg.mpr hcard_pos.le)
    _ = (Fintype.card G : ℝ)⁻¹ / 2 := by ring

end ConverseParameters

section ConverseDistributions

variable {X G : Type*} [Fintype X] [Fintype G]

private lemma sum_auditOutcome_of_support
    (x₀ : X) (f : AuditOutcome X G → ℝ)
    (hsupp : ∀ z : AuditOutcome X G, ¬(z.feat = x₀ ∧ z.label = false) → f z = 0) :
    (∑ z : AuditOutcome X G, f z) =
      ∑ g : G, (f (x₀, g, false, true) + f (x₀, g, false, false)) := by
  classical
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem x₀ (Finset.mem_univ x₀)]
  · rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    have h1 : f (x₀, g, true, true) = 0 := hsupp _ (by simp)
    have h2 : f (x₀, g, true, false) = 0 := hsupp _ (by simp)
    simp [h1, h2, add_comm]
  · intro x _ hx; rw [Fintype.sum_prod_type]; refine Finset.sum_eq_zero fun g _ ↦ ?_
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    simp [fun y b ↦ hsupp (x, g, y, b) (by simp [hx])]

private lemma sum_auditOutcome_group_of_support [DecidableEq G]
    (x₀ : X) (f : AuditOutcome X G → ℝ)
    (hsupp : ∀ z : AuditOutcome X G, ¬(z.feat = x₀ ∧ z.label = false) → f z = 0) (g : G) :
    (∑ z : AuditOutcome X G, if z.group = g then f z else 0) =
      f (x₀, g, false, true) + f (x₀, g, false, false) := by
  rw [sum_auditOutcome_of_support x₀ _ (fun z hz ↦ by split_ifs <;> [exact hsupp z hz; rfl]),
    Finset.sum_eq_single_of_mem g (Finset.mem_univ g)]
  · simp [AuditOutcome.group_apply]
  · intro g' _ hg'; simp [AuditOutcome.group_apply, ite_eq_right hg']

private lemma sum_dite_mem_eq_sum_attach [DecidableEq G]
    (Q : Finset G) (f : Q → ℝ) :
    (∑ g : G, if hg : g ∈ Q then f ⟨g, hg⟩ else 0) = ∑ g ∈ Q.attach, f g := by
  rw [show (∑ g : G, if hg : g ∈ Q then f ⟨g, hg⟩ else 0) =
      ∑ g ∈ Finset.univ.filter (· ∈ Q), if hg : g ∈ Q then f ⟨g, hg⟩ else 0 by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun g _ ↦ ?_
    by_cases hg : g ∈ Q <;> [rw [ite_eq_left hg]; rw [ite_eq_right hg, dite_eq_right hg]]]
  exact Finset.sum_bij (fun g hg ↦ ⟨g, (Finset.mem_filter.mp hg).2⟩)
    (fun _ _ ↦ Finset.mem_attach _ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun g _ ↦ ⟨g.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.2⟩, rfl⟩)
    (fun g hg ↦ by rw [dite_eq_left (Finset.mem_filter.mp hg).2])

private noncomputable def pmfOfRealFintype {Ω : Type*} [Fintype Ω] (f : Ω → ℝ)
    (hf_nn : ∀ z, 0 ≤ f z) (hf_sum : (∑ z : Ω, f z) = 1) : PMF Ω :=
  PMF.ofFintype (fun z ↦ ENNReal.ofReal (f z))
    (by rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ hf_nn z, hf_sum, ENNReal.ofReal_one])

private lemma pmfOfRealFintype_toReal {Ω : Type*} [Fintype Ω] (f : Ω → ℝ)
    (hf_nn : ∀ z, 0 ≤ f z) (hf_sum : (∑ z : Ω, f z) = 1) (z : Ω) :
    (pmfOfRealFintype f hf_nn hf_sum z).toReal = f z := by
  simp [pmfOfRealFintype, ENNReal.toReal_ofReal (hf_nn z)]

lemma sum_ite_label_eq_one {P : PMF (AuditOutcome X G)}
    {y₀ : Bool} (hsupp : ∀ z : AuditOutcome X G, z.label ≠ y₀ → (P z).toReal = 0) :
    (∑ z : AuditOutcome X G, if z.label = y₀ then (P z).toReal else 0) = 1 := by
  simp_rw [fun z : AuditOutcome X G ↦ show (if z.label = y₀ then (P z).toReal else 0) =
    (P z).toReal by by_cases hl : z.label = y₀ <;>
    [rw [ite_eq_left hl]; rw [ite_eq_right hl, hsupp z hl]]]
  exact P.sum_toReal_eq_one

lemma condLabelPMF_eq_of_label_support
    {P : PMF (AuditOutcome X G)} {y₀ : Bool}
    (hy₀ : 0 < ∑ z : AuditOutcome X G, if z.label = y₀ then (P z).toReal else 0)
    (hsupp : ∀ z : AuditOutcome X G, z.label ≠ y₀ → (P z).toReal = 0) :
    condLabelPMF P y₀ hy₀ = P := by
  ext z
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    condLabelPMF_apply, sum_ite_label_eq_one hsupp, div_one]
  by_cases hz : z.label = y₀ <;> [rw [ite_eq_left hz]; rw [ite_eq_right hz, hsupp z hz]]

variable [Nonempty G]

private lemma card_group_ne_zero : (Fintype.card G : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_ne_zero

/-- Null-hypothesis distribution `P₀` (`eq:null_hyp_dist`) supported on `(x₀, g, false, yHat)`
with `P₀(G = g) = |𝒢|⁻¹` and `P₀(Ŷ = true | G = g, Y = false) = 1 / 2`. -/
noncomputable def cvarConverseNullPMF (x₀ : X) : PMF (AuditOutcome X G) := by
  classical
  exact pmfOfRealFintype
    (fun z ↦ if z.feat = x₀ ∧ z.label = false then (Fintype.card G : ℝ)⁻¹ / 2 else 0)
    (fun z ↦ by split_ifs <;> positivity)
    (by rw [sum_auditOutcome_of_support x₀ _ fun z hz ↦ ite_eq_right hz]; simp)

@[simp] lemma cvarConverseNullPMF_toReal_support (x₀ : X) (g : G) (yHat : Bool) :
    (cvarConverseNullPMF x₀ (x₀, g, false, yHat)).toReal = (Fintype.card G : ℝ)⁻¹ / 2 := by
  classical unfold cvarConverseNullPMF; rw [pmfOfRealFintype_toReal]; simp

lemma cvarConverseNullPMF_toReal_eq_zero (x₀ : X)
    {z : AuditOutcome X G} (hz : ¬(z.feat = x₀ ∧ z.label = false)) :
    (cvarConverseNullPMF x₀ z).toReal = 0 := by
  classical unfold cvarConverseNullPMF; rw [pmfOfRealFintype_toReal, ite_eq_right hz]

/-- Alternative-hypothesis distribution `P_u` (`eq:hyp_1_dist_nQ`, `eq:hyp_1_dist_Q`) perturbed by
`± δ` on groups `g ∈ Q` according to Rademacher sign `u : Q → Bool`. -/
noncomputable def cvarConverseAltPMF
    (x₀ : X) (Q : Finset G) (δ : ℝ) (hδ : |δ| ≤ (Fintype.card G : ℝ)⁻¹ / 2)
    (u : Q → Bool) : PMF (AuditOutcome X G) := by
  classical
  let f : AuditOutcome X G → ℝ := fun z ↦
    if z.feat = x₀ ∧ z.label = false then
      if hg : z.group ∈ Q then
        (Fintype.card G : ℝ)⁻¹ / 2 + (if z.pred then 1 else -1) * δ * signBool (u ⟨z.group, hg⟩)
      else (Fintype.card G : ℝ)⁻¹ / 2
    else 0
  refine pmfOfRealFintype f (fun z ↦ ?_) (by
    rw [sum_auditOutcome_of_support x₀ f fun z hz ↦ ite_eq_right hz]
    have hpt : ∀ g : G, f (x₀, g, false, true) + f (x₀, g, false, false) =
        (Fintype.card G : ℝ)⁻¹ := fun g ↦ by
      dsimp [f]; simp only [AuditOutcome.feat_apply, AuditOutcome.group_apply,
        AuditOutcome.label_apply, AuditOutcome.pred_apply, and_self, ↓reduceIte,
        Bool.false_eq_true]
      by_cases hg : g ∈ Q <;> [simp only [dite_eq_left hg]; simp only [dite_eq_right hg]] <;> ring
    simp [hpt])
  dsimp [f]; split_ifs with hz hg hy
  · have h := abs_le.mp hδ; cases u ⟨z.group, hg⟩ <;> simp [signBool] <;> linarith
  · have h := abs_le.mp hδ; cases u ⟨z.group, hg⟩ <;> simp [signBool] <;> linarith
  · positivity
  · exact le_rfl

lemma cvarConverseAltPMF_toReal_mem
    (x₀ : X) (Q : Finset G) (δ : ℝ) (hδ : |δ| ≤ (Fintype.card G : ℝ)⁻¹ / 2)
    (u : Q → Bool) {g : G} (hg : g ∈ Q) (yHat : Bool) :
    (cvarConverseAltPMF x₀ Q δ hδ u (x₀, g, false, yHat)).toReal =
      (Fintype.card G : ℝ)⁻¹ / 2 + (if yHat then 1 else -1) * δ * signBool (u ⟨g, hg⟩) := by
  classical unfold cvarConverseAltPMF; rw [pmfOfRealFintype_toReal]; simp [dite_eq_left hg]

lemma cvarConverseAltPMF_toReal_notMem
    (x₀ : X) (Q : Finset G) (δ : ℝ) (hδ : |δ| ≤ (Fintype.card G : ℝ)⁻¹ / 2)
    (u : Q → Bool) {g : G} (hg : g ∉ Q) (yHat : Bool) :
    (cvarConverseAltPMF x₀ Q δ hδ u (x₀, g, false, yHat)).toReal =
      (Fintype.card G : ℝ)⁻¹ / 2 := by
  classical unfold cvarConverseAltPMF; rw [pmfOfRealFintype_toReal]; simp [dite_eq_right hg]

lemma cvarConverseAltPMF_toReal_eq_zero
    (x₀ : X) (Q : Finset G) (δ : ℝ) (hδ : |δ| ≤ (Fintype.card G : ℝ)⁻¹ / 2)
    (u : Q → Bool) {z : AuditOutcome X G} (hz : ¬(z.feat = x₀ ∧ z.label = false)) :
    (cvarConverseAltPMF x₀ Q δ hδ u z).toReal = 0 := by
  classical unfold cvarConverseAltPMF; rw [pmfOfRealFintype_toReal, ite_eq_right hz]

lemma condLabelPMF_cvarConverseNullPMF (x₀ : X)
    (hy₀ : 0 < ∑ z : AuditOutcome X G,
      if z.label = false then (cvarConverseNullPMF x₀ z).toReal else 0) :
    condLabelPMF (cvarConverseNullPMF x₀) false hy₀ = cvarConverseNullPMF x₀ :=
  condLabelPMF_eq_of_label_support hy₀
    (fun _ hz ↦ cvarConverseNullPMF_toReal_eq_zero x₀ (fun h ↦ hz h.2))

lemma condLabelPMF_cvarConverseAltPMF
    (x₀ : X) (Q : Finset G) (δ : ℝ) (hδ : |δ| ≤ (Fintype.card G : ℝ)⁻¹ / 2)
    (u : Q → Bool) (hy₀ : 0 < ∑ z : AuditOutcome X G,
      if z.label = false then (cvarConverseAltPMF x₀ Q δ hδ u z).toReal else 0) :
    condLabelPMF (cvarConverseAltPMF x₀ Q δ hδ u) false hy₀ =
      cvarConverseAltPMF x₀ Q δ hδ u :=
  condLabelPMF_eq_of_label_support hy₀
    (fun _ hz ↦ cvarConverseAltPMF_toReal_eq_zero x₀ Q δ hδ u (fun h ↦ hz h.2))

private lemma condGroupQoS_of_support
    (x₀ : X) (P : PMF (AuditOutcome X G))
    (hsupp : ∀ z : AuditOutcome X G, ¬(z.feat = x₀ ∧ z.label = false) → (P z).toReal = 0)
    (hm : ∀ g, groupMarginal P AuditOutcome.group g = (Fintype.card G : ℝ)⁻¹) (g : G) :
    condGroupQoS P AuditOutcome.group predIndicator g =
      Fintype.card G * (P (x₀, g, false, true)).toReal := by
  classical
  rw [condGroupQoS_eq_div (by rw [hm]; exact inv_ne_zero card_group_ne_zero), hm,
    sum_auditOutcome_group_of_support x₀ _ (fun z hz ↦ by simp [hsupp z hz])]
  simp only [predIndicator_apply, AuditOutcome.pred_apply, ↓reduceIte, Bool.false_eq_true,
    mul_one, mul_zero, add_zero]; field_simp [card_group_ne_zero]

lemma groupMarginal_cvarConverseNullPMF (x₀ : X) (g : G) :
    groupMarginal (cvarConverseNullPMF x₀) AuditOutcome.group g = (Fintype.card G : ℝ)⁻¹ := by
  classical rw [groupMarginal_apply, sum_auditOutcome_group_of_support x₀ _
    (fun _ hz ↦ cvarConverseNullPMF_toReal_eq_zero x₀ hz)]
  simp only [cvarConverseNullPMF_toReal_support]; ring

lemma condGroupQoS_cvarConverseNullPMF (x₀ : X) (g : G) :
    condGroupQoS (cvarConverseNullPMF x₀) AuditOutcome.group predIndicator g = 1 / 2 := by
  rw [condGroupQoS_of_support x₀ _ (fun _ hz ↦ cvarConverseNullPMF_toReal_eq_zero x₀ hz)
    (groupMarginal_cvarConverseNullPMF x₀), cvarConverseNullPMF_toReal_support]
  field_simp [card_group_ne_zero]

lemma cvarConverseNullPMF_mem_nullRegion (x₀ : X) (α : ℝ) :
    cvarConverseNullPMF x₀ ∈ nullRegion (fun P ↦ cvarFairness α (uniformGroupWeights G) P
      AuditOutcome.group predIndicator) := by
  rw [mem_nullRegion_iff]; by_cases hα : α < 1
  · rw [cvarFairness_eq_of_lt_one hα]
    have havg : avgQualityOfService (cvarConverseNullPMF x₀) AuditOutcome.group predIndicator
        (uniformGroupWeights G) = 1 / 2 := by
      rw [avgQualityOfService_def]; simp [condGroupQoS_cvarConverseNullPMF]
    simp [groupFairnessGap_def, condGroupQoS_cvarConverseNullPMF, havg]
  · rw [cvarFairness_def, dite_eq_right hα]

lemma groupMarginal_cvarConverseAltPMF
    (x₀ : X) (Q : Finset G) (δ : ℝ) (hδ : |δ| ≤ (Fintype.card G : ℝ)⁻¹ / 2)
    (u : Q → Bool) (g : G) :
    groupMarginal (cvarConverseAltPMF x₀ Q δ hδ u) AuditOutcome.group g =
      (Fintype.card G : ℝ)⁻¹ := by
  classical rw [groupMarginal_apply, sum_auditOutcome_group_of_support x₀ _
    (fun _ hz ↦ cvarConverseAltPMF_toReal_eq_zero x₀ Q δ hδ u hz)]
  by_cases hg : g ∈ Q
  · rw [cvarConverseAltPMF_toReal_mem x₀ Q δ hδ u hg true,
      cvarConverseAltPMF_toReal_mem x₀ Q δ hδ u hg false]; simp; ring
  · rw [cvarConverseAltPMF_toReal_notMem x₀ Q δ hδ u hg true,
      cvarConverseAltPMF_toReal_notMem x₀ Q δ hδ u hg false]; ring

lemma condGroupQoS_cvarConverseAltPMF_mem
    (x₀ : X) (Q : Finset G) (δ : ℝ) (hδ : |δ| ≤ (Fintype.card G : ℝ)⁻¹ / 2)
    (u : Q → Bool) {g : G} (hg : g ∈ Q) :
    condGroupQoS (cvarConverseAltPMF x₀ Q δ hδ u) AuditOutcome.group predIndicator g =
      1 / 2 + Fintype.card G * δ * signBool (u ⟨g, hg⟩) := by
  rw [condGroupQoS_of_support x₀ _ (fun _ hz ↦ cvarConverseAltPMF_toReal_eq_zero x₀ Q δ hδ u hz)
    (groupMarginal_cvarConverseAltPMF x₀ Q δ hδ u),
    cvarConverseAltPMF_toReal_mem x₀ Q δ hδ u hg true, ite_eq_left (rfl : (true : Bool) = true)]
  field_simp [card_group_ne_zero]

lemma condGroupQoS_cvarConverseAltPMF_notMem
    (x₀ : X) (Q : Finset G) (δ : ℝ) (hδ : |δ| ≤ (Fintype.card G : ℝ)⁻¹ / 2)
    (u : Q → Bool) {g : G} (hg : g ∉ Q) :
    condGroupQoS (cvarConverseAltPMF x₀ Q δ hδ u) AuditOutcome.group predIndicator g = 1 / 2 := by
  rw [condGroupQoS_of_support x₀ _ (fun _ hz ↦ cvarConverseAltPMF_toReal_eq_zero x₀ Q δ hδ u hz)
    (groupMarginal_cvarConverseAltPMF x₀ Q δ hδ u),
    cvarConverseAltPMF_toReal_notMem x₀ Q δ hδ u hg true]; field_simp [card_group_ne_zero]

lemma avgQualityOfService_cvarConverseAltPMF
    (x₀ : X) (Q : Finset G) (δ : ℝ) (hδ : |δ| ≤ (Fintype.card G : ℝ)⁻¹ / 2) (u : Q → Bool) :
    avgQualityOfService (cvarConverseAltPMF x₀ Q δ hδ u) AuditOutcome.group predIndicator
        (uniformGroupWeights G) = 1 / 2 + ∑ g ∈ Q.attach, δ * signBool (u g) := by
  classical
  rw [avgQualityOfService_def]
  have hpt : ∀ g : G, uniformGroupWeights G g *
      condGroupQoS (cvarConverseAltPMF x₀ Q δ hδ u) AuditOutcome.group predIndicator g =
      (Fintype.card G : ℝ)⁻¹ * (1 / 2) +
        if hg : g ∈ Q then δ * signBool (u ⟨g, hg⟩) else 0 := fun g ↦ by
    rw [uniformGroupWeights_apply]; by_cases hg : g ∈ Q
    · rw [condGroupQoS_cvarConverseAltPMF_mem x₀ Q δ hδ u hg, dite_eq_left hg]
      field_simp [card_group_ne_zero]
    · rw [condGroupQoS_cvarConverseAltPMF_notMem x₀ Q δ hδ u hg, dite_eq_right hg, add_zero]
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ card_group_ne_zero, one_mul]
  exact congrArg (1 / 2 + ·) (sum_dite_mem_eq_sum_attach Q (fun g ↦ δ * signBool (u g)))

lemma cvarConverseAltPMF_mem_altRegion
    (x₀ : X) (Q : Finset G) {α ε : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1)
    (hε_nonneg : 0 ≤ ε) (hQ_le : (Q.card : ℝ) ≤ (1 - α) * Fintype.card G)
    (hQ_half : (1 - α) * Fintype.card G / 2 ≤ Q.card)
    (hδ : |cvarTau α * cvarEpsGroup ε Q| ≤ (Fintype.card G : ℝ)⁻¹ / 2) (u : Q → Bool) :
    cvarConverseAltPMF x₀ Q (cvarTau α * cvarEpsGroup ε Q) hδ u ∈
      altRegion (fun P ↦ cvarFairness α (uniformGroupWeights G) P
        AuditOutcome.group predIndicator) ε := by
  rw [mem_altRegion_iff, cvarFairness_eq_of_lt_one hα_lt]
  have h1α : 0 < 1 - α := sub_pos.mpr hα_lt
  have hcard_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hQ_pos : (0 : ℝ) < Q.card := lt_of_lt_of_le (by positivity) hQ_half
  have hQ_mem : Q ∈ cvarFeasibleSubsets (uniformGroupWeights G) α := by
    rw [mem_cvarFeasibleSubsets_iff]; simp only [uniformGroupWeights_apply, Finset.sum_const,
      nsmul_eq_mul]; rwa [← div_eq_mul_inv, div_le_iff₀ hcard_pos]
  set δ : ℝ := cvarTau α * cvarEpsGroup ε Q
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun A : Finset G ↦
    ∑ g ∈ A, uniformGroupWeights G g * groupFairnessGap (cvarConverseAltPMF x₀ Q δ hδ u)
      AuditOutcome.group predIndicator (uniformGroupWeights G) g) hQ_mem) (inv_nonneg.mpr h1α.le))
  have htau_pos : 0 < cvarTau α := div_pos h1α hα_pos
  have hepsg_nn : 0 ≤ cvarEpsGroup ε Q := div_nonneg hε_nonneg hQ_pos.le
  set S : ℝ := ∑ h ∈ Q.attach, cvarEpsGroup ε Q * signBool (u h)
  have hS_abs : |S| ≤ ε := (Finset.abs_sum_le_sum_abs _ _).trans_eq <| by
    simp_rw [abs_mul, abs_signBool, mul_one, abs_of_nonneg hepsg_nn, Finset.sum_const,
      Finset.card_attach, nsmul_eq_mul, cvarEpsGroup_def]; field_simp [hQ_pos.ne']
  have hsum_δ : (∑ h ∈ Q.attach, δ * signBool (u h)) = cvarTau α * S := by
    dsimp [δ, S]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun h _ ↦ by ring
  have hterm : ∀ g ∈ Q.attach, cvarTau α * (cvarEpsGroup ε Q - (Fintype.card G : ℝ)⁻¹ * ε) ≤
      (Fintype.card G : ℝ)⁻¹ * |Fintype.card G * δ * signBool (u g) - cvarTau α * S| :=
      fun g _ ↦ by
    have heq : (Fintype.card G : ℝ)⁻¹ * |Fintype.card G * δ * signBool (u g) - cvarTau α * S| =
        cvarTau α * |cvarEpsGroup ε Q * signBool (u g) - (Fintype.card G : ℝ)⁻¹ * S| := by
      conv_lhs => rw [← abs_of_pos (inv_pos.mpr hcard_pos), ← abs_mul]
      conv_rhs => rw [← abs_of_pos htau_pos, ← abs_mul]
      congr 1; dsimp [δ]; field_simp [hcard_pos.ne']
    rw [heq]; refine mul_le_mul_of_nonneg_left ?_ htau_pos.le
    have hrev := abs_sub_abs_le_abs_sub (cvarEpsGroup ε Q * signBool (u g))
      ((Fintype.card G : ℝ)⁻¹ * S)
    have hl : |cvarEpsGroup ε Q * signBool (u g)| = cvarEpsGroup ε Q := by
      rw [abs_mul, abs_signBool, mul_one, abs_of_nonneg hepsg_nn]
    have hr : |(Fintype.card G : ℝ)⁻¹ * S| ≤ (Fintype.card G : ℝ)⁻¹ * ε := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hcard_pos.le)]
      exact mul_le_mul_of_nonneg_left hS_abs (inv_nonneg.mpr hcard_pos.le)
    linarith
  have hQ_sum : ∑ g ∈ Q, uniformGroupWeights G g *
      groupFairnessGap (cvarConverseAltPMF x₀ Q δ hδ u) AuditOutcome.group predIndicator
        (uniformGroupWeights G) g =
      ∑ g ∈ Q.attach, (Fintype.card G : ℝ)⁻¹ *
        |Fintype.card G * δ * signBool (u g) - cvarTau α * S| := by
    rw [← Finset.sum_attach Q]; refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [uniformGroupWeights_apply, groupFairnessGap_def,
      condGroupQoS_cvarConverseAltPMF_mem x₀ Q δ hδ u g.2,
      avgQualityOfService_cvarConverseAltPMF, hsum_δ]; congr 2; ring
  have hconst : cvarTau α * (ε - (Q.card : ℝ) * (Fintype.card G : ℝ)⁻¹ * ε) =
      ∑ _g ∈ Q.attach, cvarTau α * (cvarEpsGroup ε Q - (Fintype.card G : ℝ)⁻¹ * ε) := by
    rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul, cvarEpsGroup_def]
    field_simp [hQ_pos.ne']
  have hQ_inv_le : (Q.card : ℝ) * (Fintype.card G : ℝ)⁻¹ ≤ 1 - α := by
    rwa [← div_eq_mul_inv, div_le_iff₀ hcard_pos]
  have halpha_le : α * ε ≤ ε - (Q.card : ℝ) * (Fintype.card G : ℝ)⁻¹ * ε := by nlinarith
  rw [hQ_sum, show ε = (1 - α)⁻¹ * (cvarTau α * (α * ε)) by
    rw [cvarTau_def]; field_simp [h1α.ne', hα_pos.ne']]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left halpha_le htau_pos.le)
    (inv_nonneg.mpr h1α.le)).trans
    (mul_le_mul_of_nonneg_left (hconst ▸ Finset.sum_le_sum hterm) (inv_nonneg.mpr h1α.le))

/-- Balanced converse perturbation distribution `P_η` supported on `(x₀, g, false, yHat)` with
`P_η(x₀, g, false, 1) = |𝒢|⁻¹ / 2 + η g` and `P_η(x₀, g, false, 0) = |𝒢|⁻¹ / 2 - η g`. -/
noncomputable def cvarConversePerturbPMF
    (x₀ : X) (η : G → ℝ) (hη : ∀ g : G, |η g| ≤ (Fintype.card G : ℝ)⁻¹ / 2) :
    PMF (AuditOutcome X G) := by
  classical
  let f : AuditOutcome X G → ℝ := fun z ↦
    if z.feat = x₀ ∧ z.label = false then
      (Fintype.card G : ℝ)⁻¹ / 2 + (if z.pred then 1 else -1) * η z.group
    else 0
  refine pmfOfRealFintype f (fun z ↦ ?_) (by
    rw [sum_auditOutcome_of_support x₀ f fun z hz ↦ ite_eq_right hz]
    have hpt : ∀ g : G, f (x₀, g, false, true) + f (x₀, g, false, false) =
        (Fintype.card G : ℝ)⁻¹ := fun g ↦ by
      dsimp [f]; simp; ring
    simp [hpt])
  dsimp [f]; split_ifs with hz hy
  · have h := abs_le.mp (hη z.group); linarith
  · have h := abs_le.mp (hη z.group); linarith
  · exact le_rfl

lemma cvarConversePerturbPMF_toReal_support
    (x₀ : X) (η : G → ℝ) (hη : ∀ g : G, |η g| ≤ (Fintype.card G : ℝ)⁻¹ / 2)
    (g : G) (yHat : Bool) :
    (cvarConversePerturbPMF x₀ η hη (x₀, g, false, yHat)).toReal =
      (Fintype.card G : ℝ)⁻¹ / 2 + (if yHat then 1 else -1) * η g := by
  classical unfold cvarConversePerturbPMF; rw [pmfOfRealFintype_toReal]; simp

lemma cvarConversePerturbPMF_toReal_eq_zero
    (x₀ : X) (η : G → ℝ) (hη : ∀ g : G, |η g| ≤ (Fintype.card G : ℝ)⁻¹ / 2)
    {z : AuditOutcome X G} (hz : ¬(z.feat = x₀ ∧ z.label = false)) :
    (cvarConversePerturbPMF x₀ η hη z).toReal = 0 := by
  classical unfold cvarConversePerturbPMF; rw [pmfOfRealFintype_toReal, ite_eq_right hz]

lemma condLabelPMF_cvarConversePerturbPMF
    (x₀ : X) (η : G → ℝ) (hη : ∀ g : G, |η g| ≤ (Fintype.card G : ℝ)⁻¹ / 2)
    (hy₀ : 0 < ∑ z : AuditOutcome X G,
      if z.label = false then (cvarConversePerturbPMF x₀ η hη z).toReal else 0) :
    condLabelPMF (cvarConversePerturbPMF x₀ η hη) false hy₀ =
      cvarConversePerturbPMF x₀ η hη :=
  condLabelPMF_eq_of_label_support hy₀
    (fun _ hz ↦ cvarConversePerturbPMF_toReal_eq_zero x₀ η hη (fun h ↦ hz h.2))

lemma groupMarginal_cvarConversePerturbPMF
    (x₀ : X) (η : G → ℝ) (hη : ∀ g : G, |η g| ≤ (Fintype.card G : ℝ)⁻¹ / 2) (g : G) :
    groupMarginal (cvarConversePerturbPMF x₀ η hη) AuditOutcome.group g =
      (Fintype.card G : ℝ)⁻¹ := by
  classical
  rw [groupMarginal_apply, sum_auditOutcome_group_of_support x₀ _
    (fun _ hz ↦ cvarConversePerturbPMF_toReal_eq_zero x₀ η hη hz)]
  rw [cvarConversePerturbPMF_toReal_support, cvarConversePerturbPMF_toReal_support]
  simp; ring

lemma condGroupQoS_cvarConversePerturbPMF
    (x₀ : X) (η : G → ℝ) (hη : ∀ g : G, |η g| ≤ (Fintype.card G : ℝ)⁻¹ / 2) (g : G) :
    condGroupQoS (cvarConversePerturbPMF x₀ η hη) AuditOutcome.group predIndicator g =
      1 / 2 + Fintype.card G * η g := by
  rw [condGroupQoS_of_support x₀ _
      (fun _ hz ↦ cvarConversePerturbPMF_toReal_eq_zero x₀ η hη hz)
      (groupMarginal_cvarConversePerturbPMF x₀ η hη),
    cvarConversePerturbPMF_toReal_support, ite_eq_left (rfl : (true : Bool) = true)]
  field_simp [card_group_ne_zero]

lemma avgQualityOfService_cvarConversePerturbPMF
    (x₀ : X) (η : G → ℝ) (hη : ∀ g : G, |η g| ≤ (Fintype.card G : ℝ)⁻¹ / 2)
    (hη_sum : ∑ g : G, η g = 0) :
    avgQualityOfService (cvarConversePerturbPMF x₀ η hη) AuditOutcome.group predIndicator
      (uniformGroupWeights G) = 1 / 2 := by
  rw [avgQualityOfService_def]
  simp_rw [uniformGroupWeights_apply, condGroupQoS_cvarConversePerturbPMF, mul_add]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ card_group_ne_zero, one_mul]
  have hzero : (∑ g : G, (Fintype.card G : ℝ)⁻¹ * ((Fintype.card G : ℝ) * η g)) = 0 := by
    simp_rw [← mul_assoc, inv_mul_cancel₀ card_group_ne_zero, one_mul]; exact hη_sum
  rw [hzero, add_zero]

lemma cvarConversePerturbPMF_mem_altRegion
    (x₀ : X) (η : G → ℝ) (hη : ∀ g : G, |η g| ≤ (Fintype.card G : ℝ)⁻¹ / 2)
    (hη_sum : ∑ g : G, η g = 0) {Q : Finset G} {α ε : ℝ} (hα_lt : α < 1)
    (hQ_mem : Q ∈ cvarFeasibleSubsets (uniformGroupWeights G) α)
    (hε_le : ε ≤ (1 - α)⁻¹ * ∑ g ∈ Q, |η g|) :
    cvarConversePerturbPMF x₀ η hη ∈
      altRegion (fun P ↦ cvarFairness α (uniformGroupWeights G) P
        AuditOutcome.group predIndicator) ε := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα_lt
  rw [mem_altRegion_iff, cvarFairness_eq_of_lt_one hα_lt]
  refine hε_le.trans (mul_le_mul_of_nonneg_left (le_trans ?_ (Finset.le_sup' (fun A : Finset G ↦
    ∑ g ∈ A, uniformGroupWeights G g * groupFairnessGap (cvarConversePerturbPMF x₀ η hη)
      AuditOutcome.group predIndicator (uniformGroupWeights G) g) hQ_mem))
    (inv_nonneg.mpr h1α.le))
  refine Finset.sum_le_sum fun g _ ↦ ?_
  have hterm : uniformGroupWeights G g * groupFairnessGap (cvarConversePerturbPMF x₀ η hη)
      AuditOutcome.group predIndicator (uniformGroupWeights G) g = |η g| := by
    rw [uniformGroupWeights_apply, groupFairnessGap_def,
      condGroupQoS_cvarConversePerturbPMF x₀ η hη g,
      avgQualityOfService_cvarConversePerturbPMF x₀ η hη hη_sum,
      show 1 / 2 + Fintype.card G * η g - 1 / 2 = (Fintype.card G : ℝ) * η g by ring,
      abs_mul, abs_of_nonneg (Nat.cast_nonneg _), ← mul_assoc,
      inv_mul_cancel₀ card_group_ne_zero, one_mul]
  exact hterm.ge

end ConverseDistributions

section IngsterSuslinaChiSq

/-- Uniform distribution over a finite nonempty type `U`. -/
noncomputable def uniformPMF (U : Type*) [Fintype U] [Nonempty U] : PMF U :=
  PMF.ofFintype (fun _ ↦ (Fintype.card U : ℝ≥0∞)⁻¹) (by
    have h0 : (Fintype.card U : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [ENNReal.mul_inv_cancel h0 (ENNReal.natCast_ne_top _)])

@[simp] lemma uniformPMF_apply {U : Type*} [Fintype U] [Nonempty U] (u : U) :
    uniformPMF U u = (Fintype.card U : ℝ≥0∞)⁻¹ := by rfl

/-- Uniform mixture of `n`-fold i.i.d. product distributions over `{P_u}_{u ∈ U}`. -/
noncomputable def mixProductPMF {Z U : Type*} [Fintype U] [Nonempty U]
    (P : U → PMF Z) (n : ℕ) : PMF (Fin n → Z) :=
  (uniformPMF U).bind fun u ↦ iidProductPMF (P u) n

lemma mixProductPMF_def {Z U : Type*} [Fintype U] [Nonempty U] (P : U → PMF Z) (n : ℕ) :
    mixProductPMF P n = (uniformPMF U).bind fun u ↦ iidProductPMF (P u) n := by rfl

lemma mixProductPMF_toReal_apply {Z U : Type*} [Fintype U] [Nonempty U]
    (P : U → PMF Z) (n : ℕ) (ω : Fin n → Z) :
    (mixProductPMF P n ω).toReal =
      (Fintype.card U : ℝ)⁻¹ * ∑ u : U, ∏ i : Fin n, (P u (ω i)).toReal := by
  rw [mixProductPMF_def, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun u _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  simp_rw [ENNReal.toReal_mul, uniformPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    iidProductPMF_apply, ENNReal.toReal_prod, ← Finset.mul_sum]

private lemma sum_pi_prod_eq_sum_pow {Z : Type*} [Fintype Z] (n : ℕ) (f : Z → ℝ) :
    (∑ ω : Fin n → Z, ∏ i : Fin n, f (ω i)) = (∑ z : Z, f z) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    let e : (Fin (n + 1) → Z) ≃ Z × (Fin n → Z) :=
      ⟨fun ω ↦ (ω 0, Fin.tail ω), fun p ↦ Fin.cons p.1 p.2,
       fun ω ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i,
       fun p ↦ Prod.ext rfl (funext fun _ ↦ rfl)⟩
    rw [← Equiv.sum_comp e.symm]
    simp only [e, Equiv.coe_fn_symm_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [Fintype.sum_prod_type]; dsimp only; rw [← Finset.sum_mul_sum, ih]

private lemma sum_fintype_measureReal_singleton {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (∑ x : Ω, μ.real {x}) = 1 := by
  have h1 : (∑ x : Ω, μ {x}) = 1 := by
    have hts := (μ.tsum_indicator_apply_singleton Set.univ MeasurableSet.univ).symm
    simp only [Set.indicator_univ, tsum_fintype] at hts; rw [← hts, measure_univ]
  simp [Measure.real, ← ENNReal.toReal_sum fun x _ ↦ measure_ne_top μ {x}, h1]

/-- Exact finite-type Pearson `χ²`-divergence formula for probability measures `μ ≪ ν`. -/
lemma chiSqDiv_fintype_toReal {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h_ac : ∀ x : Ω, ν {x} = 0 → μ {x} = 0) :
    chiSqDiv μ ν ≠ ∞ ∧
      (chiSqDiv μ ν).toReal = (∑ x : Ω, (μ.real {x}) ^ 2 / ν.real {x}) - 1 := by
  have hμν : μ ≪ ν := Measure.AbsolutelyContinuous.mk fun s hs hνs ↦ by
    rw [← μ.tsum_indicator_apply_singleton s hs, tsum_fintype]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]
      exact h_ac x (measure_mono_null (Set.singleton_subset_iff.mpr hx) hνs)
    · rw [Set.indicator_of_notMem hx]
  have hchi : chiSqDiv μ ν =
      ∑ x : Ω, ENNReal.ofReal (((μ.rnDeriv ν x).toReal - 1) ^ 2) * ν {x} := by
    rw [chiSqDiv_of_ac hμν, lintegral_fintype]
  have hne : ∀ x ∈ Finset.univ, ENNReal.ofReal (((μ.rnDeriv ν x).toReal - 1) ^ 2) * ν {x} ≠ ∞ :=
    fun x _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν {x})
  refine ⟨by rw [hchi, ← lt_top_iff_ne_top]; exact ENNReal.sum_lt_top.mpr fun x hx ↦
    (hne x hx).lt_top, ?_⟩
  rw [hchi, ENNReal.toReal_sum hne]
  have hterm : ∀ x : Ω, (ENNReal.ofReal (((μ.rnDeriv ν x).toReal - 1) ^ 2) * ν {x}).toReal =
      (μ.real {x}) ^ 2 / ν.real {x} - 2 * μ.real {x} + ν.real {x} := fun x ↦ by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]
    change ((μ.rnDeriv ν x).toReal - 1) ^ 2 * ν.real {x} = _
    by_cases hν0 : ν {x} = 0
    · simp [Measure.real, hν0, h_ac x hν0]
    · have hν_top : ν {x} ≠ ∞ := measure_ne_top ν {x}
      have hrn : (μ.rnDeriv ν x).toReal = μ.real {x} / ν.real {x} := by
        rw [Measure.rnDeriv_eq_measure_singleton_div hν0 hν_top, ENNReal.toReal_div]; rfl
      have hν_pos : 0 < ν.real {x} := ENNReal.toReal_pos hν0 hν_top
      rw [hrn]; field_simp [hν_pos.ne']; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_fintype_measureReal_singleton μ, sum_fintype_measureReal_singleton ν]; ring

private lemma chiSq_inner_sum_eq {X G : Type*} [Fintype X] [Fintype G] [Nonempty G]
    (x₀ : X) (Q : Finset G) (δ : ℝ) (hδ : |δ| ≤ (Fintype.card G : ℝ)⁻¹ / 2)
    (u u' : Q → Bool) :
    (∑ z : AuditOutcome X G, (cvarConverseAltPMF x₀ Q δ hδ u z).toReal *
        (cvarConverseAltPMF x₀ Q δ hδ u' z).toReal / (cvarConverseNullPMF x₀ z).toReal) =
      1 + ∑ g ∈ Q.attach, 4 * Fintype.card G * δ ^ 2 * signBool (u g) * signBool (u' g) := by
  classical
  have hcard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [sum_auditOutcome_of_support x₀ _
    (fun z hz ↦ by simp [cvarConverseNullPMF_toReal_eq_zero x₀ hz])]
  let term : G → ℝ := fun g ↦
    if hg : g ∈ Q then 4 * Fintype.card G * δ ^ 2 * signBool (u ⟨g, hg⟩) * signBool (u' ⟨g, hg⟩)
    else 0
  have hpt : ∀ g : G,
      (cvarConverseAltPMF x₀ Q δ hδ u (x₀, g, false, true)).toReal *
          (cvarConverseAltPMF x₀ Q δ hδ u' (x₀, g, false, true)).toReal /
          (cvarConverseNullPMF x₀ (x₀, g, false, true)).toReal +
        (cvarConverseAltPMF x₀ Q δ hδ u (x₀, g, false, false)).toReal *
          (cvarConverseAltPMF x₀ Q δ hδ u' (x₀, g, false, false)).toReal /
          (cvarConverseNullPMF x₀ (x₀, g, false, false)).toReal =
        (Fintype.card G : ℝ)⁻¹ + term g := fun g ↦ by
    rw [cvarConverseNullPMF_toReal_support, cvarConverseNullPMF_toReal_support]
    by_cases hg : g ∈ Q
    · dsimp [term]; rw [dite_eq_left hg, cvarConverseAltPMF_toReal_mem x₀ Q δ hδ u hg true,
        cvarConverseAltPMF_toReal_mem x₀ Q δ hδ u' hg true,
        cvarConverseAltPMF_toReal_mem x₀ Q δ hδ u hg false,
        cvarConverseAltPMF_toReal_mem x₀ Q δ hδ u' hg false]; simp; field_simp [hcard]; ring
    · dsimp [term]; rw [dite_eq_right hg, add_zero,
        cvarConverseAltPMF_toReal_notMem x₀ Q δ hδ u hg true,
        cvarConverseAltPMF_toReal_notMem x₀ Q δ hδ u' hg true,
        cvarConverseAltPMF_toReal_notMem x₀ Q δ hδ u hg false,
        cvarConverseAltPMF_toReal_notMem x₀ Q δ hδ u' hg false]; field_simp [hcard]; ring
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_inv_cancel₀ hcard]
  exact congrArg (1 + ·) (sum_dite_mem_eq_sum_attach Q
    (fun g ↦ 4 * Fintype.card G * δ ^ 2 * signBool (u g) * signBool (u' g)))

private lemma sum_prod_exp_signBool {Q : Type*} [Fintype Q] [DecidableEq Q] (a : Q → ℝ) :
    (∑ u' : Q → Bool, ∏ g : Q, Real.exp (a g * signBool (u' g))) =
      2 ^ Fintype.card Q * ∏ g : Q, Real.cosh (a g) := by
  rw [← Fintype.prod_sum fun g b ↦ Real.exp (a g * signBool b)]
  simp_rw [fun g : Q ↦ show (∑ b : Bool, Real.exp (a g * signBool b)) = 2 * Real.cosh (a g) by
    rw [Fintype.sum_bool, signBool_true, signBool_false, mul_one, mul_neg_one, Real.cosh_eq]
    ring, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

private lemma chiSq_product_quad_eq {Z U : Type*} [Fintype Z] [Fintype U] [Nonempty U]
    (P₀ : PMF Z) (P : U → PMF Z) (n : ℕ)
    [MeasurableSpace (Fin n → Z)] [MeasurableSingletonClass (Fin n → Z)] :
    (∑ ω : Fin n → Z, (((mixProductPMF P n).toMeasure).real {ω}) ^ 2 /
        ((iidProductPMF P₀ n).toMeasure).real {ω}) =
      (Fintype.card U : ℝ)⁻¹ ^ 2 * ∑ u : U, ∑ u' : U,
        (∑ z : Z, (P u z).toReal * (P u' z).toReal / (P₀ z).toReal) ^ n := by
  simp_rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    mixProductPMF_toReal_apply, iidProductPMF_apply, ENNReal.toReal_prod]
  have hpt : ∀ ω : Fin n → Z,
      ((Fintype.card U : ℝ)⁻¹ * ∑ u : U, ∏ i : Fin n, (P u (ω i)).toReal) ^ 2 /
          ∏ i : Fin n, (P₀ (ω i)).toReal =
        (Fintype.card U : ℝ)⁻¹ ^ 2 * ∑ u : U, ∑ u' : U,
          ∏ i : Fin n, ((P u (ω i)).toReal * (P u' (ω i)).toReal / (P₀ (ω i)).toReal) :=
      fun ω ↦ by
    rw [mul_pow, sq (∑ u : U, _), Finset.sum_mul_sum, mul_div_assoc, Finset.sum_div]
    congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun u' _ ↦ ?_
    simp_rw [Finset.prod_div_distrib, Finset.prod_mul_distrib]
  simp_rw [hpt, ← Finset.mul_sum]; congr 1
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u' _ ↦ ?_
  exact sum_pi_prod_eq_sum_pow (Z := Z) n
    (fun z ↦ (P u z).toReal * (P u' z).toReal / (P₀ z).toReal)

private lemma chiSq_inner_sum_perturb_eq {X G : Type*} [Fintype X] [Fintype G] [Nonempty G]
    (x₀ : X) (η₁ η₂ : G → ℝ)
    (hη₁ : ∀ g : G, |η₁ g| ≤ (Fintype.card G : ℝ)⁻¹ / 2)
    (hη₂ : ∀ g : G, |η₂ g| ≤ (Fintype.card G : ℝ)⁻¹ / 2) :
    (∑ z : AuditOutcome X G,
        (cvarConversePerturbPMF x₀ η₁ hη₁ z).toReal *
          (cvarConversePerturbPMF x₀ η₂ hη₂ z).toReal /
          (cvarConverseNullPMF x₀ z).toReal) =
      1 + 4 * Fintype.card G * ∑ g : G, η₁ g * η₂ g := by
  classical
  have hcard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [sum_auditOutcome_of_support x₀ _
    (fun z hz ↦ by simp [cvarConverseNullPMF_toReal_eq_zero x₀ hz])]
  have hpt : ∀ g : G,
      (cvarConversePerturbPMF x₀ η₁ hη₁ (x₀, g, false, true)).toReal *
          (cvarConversePerturbPMF x₀ η₂ hη₂ (x₀, g, false, true)).toReal /
          (cvarConverseNullPMF x₀ (x₀, g, false, true)).toReal +
        (cvarConversePerturbPMF x₀ η₁ hη₁ (x₀, g, false, false)).toReal *
          (cvarConversePerturbPMF x₀ η₂ hη₂ (x₀, g, false, false)).toReal /
          (cvarConverseNullPMF x₀ (x₀, g, false, false)).toReal =
        (Fintype.card G : ℝ)⁻¹ + 4 * Fintype.card G * (η₁ g * η₂ g) := fun g ↦ by
    rw [cvarConverseNullPMF_toReal_support, cvarConverseNullPMF_toReal_support,
      cvarConversePerturbPMF_toReal_support, cvarConversePerturbPMF_toReal_support,
      cvarConversePerturbPMF_toReal_support, cvarConversePerturbPMF_toReal_support]
    simp; field_simp [hcard]; ring
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_inv_cancel₀ hcard, ← Finset.mul_sum]

private lemma chiSq_perturb_rademacher_bound {X G : Type*}
    [Fintype X] [Fintype G] [Nonempty G] (x₀ : X) (n k : ℕ)
    (η : (Fin k → Bool) → G → ℝ)
    (hη : ∀ u g, |η u g| ≤ (Fintype.card G : ℝ)⁻¹ / 2)
    (c rhs : ℝ)
    (hinner : ∀ u u' : Fin k → Bool,
      4 * (Fintype.card G : ℝ) * ∑ g : G, η u g * η u' g =
        c * ∑ i : Fin k, signBool (u i) * signBool (u' i))
    (hrhs : (k : ℝ) * ((n : ℝ) * c) ^ 2 / 2 ≤ rhs) :
    let P₀ := cvarConverseNullPMF (X := X) (G := G) x₀
    let P : (Fin k → Bool) → PMF (AuditOutcome X G) :=
      fun u ↦ cvarConversePerturbPMF x₀ (η u) (hη u)
    let _ : MeasurableSpace (Fin n → AuditOutcome X G) := ⊤
    chiSqDiv (mixProductPMF P n).toMeasure (iidProductPMF P₀ n).toMeasure ≠ ∞ ∧
      (chiSqDiv (mixProductPMF P n).toMeasure (iidProductPMF P₀ n).toMeasure).toReal ≤
        Real.exp rhs - 1 := by
  classical
  intro P₀ P mΩ
  have hms : MeasurableSingletonClass (Fin n → AuditOutcome X G) := ⟨fun _ ↦ trivial⟩
  let μ := (mixProductPMF P n).toMeasure
  let ν := (iidProductPMF P₀ n).toMeasure
  have h_ac : ∀ ω : Fin n → AuditOutcome X G, ν {ω} = 0 → μ {ω} = 0 := fun ω hνω ↦ by
    have hνω' : (iidProductPMF P₀ n ω).toReal = 0 := by
      rw [show ν {ω} = iidProductPMF P₀ n ω from PMF.toMeasure_apply_singleton _ _ trivial] at hνω
      simp [hνω]
    rw [iidProductPMF_apply, ENNReal.toReal_prod, Finset.prod_eq_zero_iff] at hνω'
    obtain ⟨i, -, hi0⟩ := hνω'
    have hnot : ¬((ω i).feat = x₀ ∧ (ω i).label = false) := fun hsup ↦ by
      rcases hωi : ω i with ⟨x, g, y, yHat⟩
      simp only [hωi, AuditOutcome.feat_apply, AuditOutcome.label_apply] at hsup
      have hpos : 0 < (P₀ (ω i)).toReal := by
        rw [hωi, hsup.1, hsup.2]; dsimp [P₀]; rw [cvarConverseNullPMF_toReal_support]; positivity
      linarith
    have hμ_zero : (mixProductPMF P n ω).toReal = 0 := by
      rw [mixProductPMF_toReal_apply]
      have hpu0 : ∀ u : Fin k → Bool, (∏ j : Fin n, (P u (ω j)).toReal) = 0 := fun u ↦
        Finset.prod_eq_zero (Finset.mem_univ i)
          (cvarConversePerturbPMF_toReal_eq_zero x₀ (η u) (hη u) hnot)
      simp_rw [hpu0, Finset.sum_const_zero, mul_zero]
    rw [show μ {ω} = mixProductPMF P n ω from PMF.toMeasure_apply_singleton _ _ trivial]
    rwa [ENNReal.toReal_eq_zero_iff, or_iff_left (PMF.apply_ne_top _ _)] at hμ_zero
  obtain ⟨hfin, hchi_eq⟩ := chiSqDiv_fintype_toReal (μ := μ) (ν := ν) h_ac
  refine ⟨hfin, ?_⟩
  let A : ℝ := (n : ℝ) * c
  have hexp_bound : ∀ u u' : Fin k → Bool,
      (∑ z : AuditOutcome X G, (P u z).toReal * (P u' z).toReal / (P₀ z).toReal) ^ n ≤
        ∏ i : Fin k, Real.exp (A * signBool (u i) * signBool (u' i)) := fun u u' ↦ by
    have hnn : 0 ≤ ∑ z : AuditOutcome X G, (P u z).toReal * (P u' z).toReal / (P₀ z).toReal :=
      Finset.sum_nonneg fun z _ ↦ by positivity
    rw [chiSq_inner_sum_perturb_eq x₀ (η u) (η u') (hη u) (hη u'), hinner u u'] at hnn ⊢
    calc (1 + c * ∑ i : Fin k, signBool (u i) * signBool (u' i)) ^ n
        ≤ (Real.exp (c * ∑ i : Fin k, signBool (u i) * signBool (u' i))) ^ n :=
          pow_le_pow_left₀ hnn ((add_comm 1 _).trans_le (Real.add_one_le_exp _)) n
      _ = Real.exp (∑ i : Fin k, A * signBool (u i) * signBool (u' i)) := by
          rw [← Real.exp_nat_mul, Finset.mul_sum, Finset.mul_sum]
          exact congrArg Real.exp (Finset.sum_congr rfl fun i _ ↦ by dsimp [A]; ring)
      _ = ∏ i : Fin k, Real.exp (A * signBool (u i) * signBool (u' i)) := Real.exp_sum _ _
  have hsum_u' : ∀ u : Fin k → Bool, (∑ u' : Fin k → Bool,
      ∏ i : Fin k, Real.exp (A * signBool (u i) * signBool (u' i))) ≤
        2 ^ k * Real.exp ((k : ℝ) * A ^ 2 / 2) := fun u ↦ by
    rw [sum_prod_exp_signBool (fun i ↦ A * signBool (u i)), Fintype.card_fin]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∏ i : Fin k, Real.cosh (A * signBool (u i))
        ≤ ∏ i : Fin k, Real.exp ((A * signBool (u i)) ^ 2 / 2) := by
          gcongr with i; exact Real.cosh_le_exp_half_sq _
      _ = Real.exp ((k : ℝ) * A ^ 2 / 2) := by
          simp_rw [mul_pow, signBool_sq, mul_one, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, ← Real.exp_nat_mul]; congr 1; ring
  have hU : (Fintype.card (Fin k → Bool) : ℝ) = 2 ^ k := by simp [Fintype.card_bool]
  have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hquad_le : (∑ ω : Fin n → AuditOutcome X G, (μ.real {ω}) ^ 2 / ν.real {ω}) ≤
      Real.exp ((k : ℝ) * A ^ 2 / 2) := by
    rw [chiSq_product_quad_eq P₀ P n]
    calc (Fintype.card (Fin k → Bool) : ℝ)⁻¹ ^ 2 *
          ∑ u : Fin k → Bool, ∑ u' : Fin k → Bool,
            (∑ z : AuditOutcome X G, (P u z).toReal * (P u' z).toReal / (P₀ z).toReal) ^ n
        ≤ (Fintype.card (Fin k → Bool) : ℝ)⁻¹ ^ 2 *
            ∑ _u : Fin k → Bool, (2 ^ k * Real.exp ((k : ℝ) * A ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦
            (Finset.sum_le_sum fun u' _ ↦ hexp_bound u u').trans (hsum_u' u)) (sq_nonneg _)
      _ = Real.exp ((k : ℝ) * A ^ 2 / 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hU]; field_simp [h2]
  rw [hchi_eq]
  exact sub_le_sub_right (hquad_le.trans (Real.exp_le_exp.mpr hrhs)) 1

/-- **Ingster–Suslina `χ²` Mixture Bound (`lem:main_chi_bound_cvar`, `eq:Ingster_inequality`)**:
For uniform group weights `w_g = |𝒢|⁻¹`, `α ∈ (0, 1 - |𝒢|⁻¹]`, `ε ∈ (0, 1 / 4]`, there exist
`P₀ ∈ nullRegion` and `{P_u}_{u ∈ U} ⊂ altRegion ε` via balanced perturbations whose uniform
`n`-fold product mixture satisfies
`χ²(𝔼_u[P_u^n] ‖ P₀^n) ≤ exp(128 (1 - α) n² ε⁴ / (α⁴ |𝒢|)) - 1`,
with `P₀(Y = 0) = P_u(Y = 0) = 1`. -/
theorem lem_main_chi_bound_cvar {X G : Type*}
    [Fintype X] [Nonempty X] [Fintype G] [Nonempty G]
    {α ε : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1 - (Fintype.card G : ℝ)⁻¹)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) (n : ℕ) :
    ∃ (P₀ : PMF (AuditOutcome X G)) (k : ℕ) (P : (Fin k → Bool) → PMF (AuditOutcome X G)),
      (∀ g : G, groupMarginal P₀ AuditOutcome.group g = (Fintype.card G : ℝ)⁻¹) ∧
      (∀ (u : Fin k → Bool) (g : G),
        groupMarginal (P u) AuditOutcome.group g = (Fintype.card G : ℝ)⁻¹) ∧
      P₀ ∈ nullRegion (fun μ ↦ cvarFairness α (uniformGroupWeights G) μ
        AuditOutcome.group predIndicator) ∧
      (∀ u : Fin k → Bool, P u ∈ altRegion (fun μ ↦ cvarFairness α (uniformGroupWeights G) μ
        AuditOutcome.group predIndicator) ε) ∧
      (∀ u : Fin k → Bool,
        0 < ∑ z : AuditOutcome X G, if z.label = false then (P u z).toReal else 0) ∧
      (0 < ∑ z : AuditOutcome X G, if z.label = false then (P₀ z).toReal else 0) ∧
      (∀ hy₀ : 0 < ∑ z : AuditOutcome X G, if z.label = false then (P₀ z).toReal else 0,
        condLabelPMF P₀ false hy₀ = P₀) ∧
      (∀ (u : Fin k → Bool) (hy₁ : 0 < ∑ z : AuditOutcome X G,
          if z.label = false then (P u z).toReal else 0),
        condLabelPMF (P u) false hy₁ = P u) ∧
      (let _ : MeasurableSpace (Fin n → AuditOutcome X G) := ⊤
       let μ := (mixProductPMF P n).toMeasure
       let ν := (iidProductPMF P₀ n).toMeasure
       chiSqDiv μ ν ≠ ∞ ∧
         (chiSqDiv μ ν).toReal ≤
           Real.exp (128 * (1 - α) * (n : ℝ) ^ 2 * ε ^ 4 / (α ^ 4 * Fintype.card G)) - 1) := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hcard_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hα_lt : α < 1 := lt_of_le_of_lt hα_le (sub_lt_self 1 (inv_pos.mpr hcard_pos))
  have h1α : 0 < 1 - α := sub_pos.mpr hα_lt
  let P₀ := cvarConverseNullPMF (X := X) (G := G) x₀
  by_cases htwo : 2 ≤ (1 - α) * Fintype.card G
  · set m : ℕ := ⌊(1 - α) * (Fintype.card G : ℝ) / 2⌋₊
    have hm_pos : 1 ≤ m := Nat.le_floor (by norm_num; linarith)
    have hm_real_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    have h2m_le : (2 * m : ℝ) ≤ (1 - α) * Fintype.card G := by
      have hf := Nat.floor_le (by positivity : 0 ≤ (1 - α) * (Fintype.card G : ℝ) / 2)
      linarith
    have hm_quarter : (1 - α) * Fintype.card G / 4 ≤ m := by
      by_cases h4 : (1 - α) * (Fintype.card G : ℝ) < 4
      · have : (1 : ℝ) ≤ m := mod_cast hm_pos; linarith
      · rw [not_lt] at h4
        have hlt := Nat.lt_floor_add_one ((1 - α) * (Fintype.card G : ℝ) / 2)
        linarith
    have h2m_card : 2 * m ≤ Fintype.card G := by
      have : (2 * m : ℝ) ≤ (Fintype.card G : ℝ) := h2m_le.trans <| by
        nlinarith [hα_pos.le, hcard_pos.le]
      exact_mod_cast this
    let ι : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
    let pairFun : Fin m × Bool → G := fun p ↦ ι.symm ⟨2 * p.1.1 + if p.2 then 0 else 1, by
      have := p.1.2; cases p.2 <;> simp <;> omega⟩
    have hpair_inj : Function.Injective pairFun := fun p₁ p₂ h ↦ by
      have hidx := congrArg Fin.val (ι.symm.injective h)
      rcases p₁ with ⟨⟨i₁, hi₁⟩, b₁⟩; rcases p₂ with ⟨⟨i₂, hi₂⟩, b₂⟩
      cases b₁ <;> cases b₂ <;> simp at hidx <;>
        [exact Prod.ext (Fin.ext (by omega)) rfl; omega; omega;
         exact Prod.ext (Fin.ext (by omega)) rfl]
    let Q : Finset G := Finset.univ.image pairFun
    have hQ_card : Q.card = 2 * m := by
      rw [Finset.card_image_of_injective _ hpair_inj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_bool]; ring
    have hQ_mem : Q ∈ cvarFeasibleSubsets (uniformGroupWeights G) α := by
      rw [mem_cvarFeasibleSubsets_iff, Finset.sum_congr rfl fun g _ ↦ uniformGroupWeights_apply g,
        Finset.sum_const, nsmul_eq_mul, hQ_card, ← div_eq_mul_inv, div_le_iff₀ hcard_pos]
      simpa using h2m_le
    let δ : ℝ := (1 - α) * ε / (2 * (m : ℝ))
    have hδ_nn : 0 ≤ δ := by positivity
    have hδ_le : δ ≤ (Fintype.card G : ℝ)⁻¹ / 2 := by
      have h2m_ge : (1 - α) * Fintype.card G / 2 ≤ 2 * (m : ℝ) := by linarith
      calc δ = (1 - α) * ε / (2 * (m : ℝ)) := rfl
        _ ≤ (1 - α) * ε / ((1 - α) * Fintype.card G / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) h2m_ge
        _ = 2 * ε * (Fintype.card G : ℝ)⁻¹ := by field_simp [h1α.ne', hcard_pos.ne']
        _ ≤ 2 * (1 / 4 : ℝ) * (Fintype.card G : ℝ)⁻¹ := by gcongr
        _ = (Fintype.card G : ℝ)⁻¹ / 2 := by ring
    let η : (Fin m → Bool) → G → ℝ := fun u g ↦
      if h : (ι g).1 < 2 * m then
        (if (ι g).1 % 2 = 0 then δ else -δ) * signBool (u ⟨(ι g).1 / 2, by omega⟩)
      else 0
    have hη : ∀ u g, |η u g| ≤ (Fintype.card G : ℝ)⁻¹ / 2 := fun u g ↦ by
      dsimp [η]; split_ifs
      · rw [abs_mul, abs_signBool, mul_one, abs_of_nonneg hδ_nn]; exact hδ_le
      · rw [abs_mul, abs_signBool, mul_one, abs_neg, abs_of_nonneg hδ_nn]; exact hδ_le
      · rw [abs_zero]; positivity
    have hη_notMem : ∀ u {g : G}, g ∉ Q → η u g = 0 := fun u g hg ↦ by
      dsimp [η]; by_cases hlt : (ι g).1 < 2 * m
      · exfalso; apply hg; rw [Finset.mem_image]
        refine ⟨(⟨(ι g).1 / 2, by omega⟩, decide ((ι g).1 % 2 = 0)), Finset.mem_univ _, ?_⟩
        dsimp [pairFun]; apply ι.injective; simp only [Equiv.apply_symm_apply]; ext
        rcases Nat.mod_two_eq_zero_or_one (ι g).1 with hm0 | hm1
        · simp [hm0]; omega
        · simp [hm1]; omega
      · exact dite_eq_right hlt
    have hη_true : ∀ u (j : Fin m), η u (pairFun (j, true)) = δ * signBool (u j) := fun u j ↦ by
      have hidx : (ι (pairFun (j, true))).1 = 2 * j.1 := by simp [pairFun]
      have hj : (ι (pairFun (j, true))).1 < 2 * m := by rw [hidx]; omega
      dsimp [η]; rw [dite_eq_left hj]; simp only [hidx, ↓reduceIte, Nat.mul_mod_right]
      exact congrArg (fun k : Fin m ↦ δ * signBool (u k)) (Fin.ext (by dsimp; omega))
    have hη_false : ∀ u (j : Fin m), η u (pairFun (j, false)) = -δ * signBool (u j) :=
        fun u j ↦ by
      have hidx : (ι (pairFun (j, false))).1 = 2 * j.1 + 1 := by simp [pairFun]
      have hj : (ι (pairFun (j, false))).1 < 2 * m := by rw [hidx]; omega
      dsimp [η]; rw [dite_eq_left hj]
      have hmod : (2 * j.1 + 1) % 2 ≠ 0 := by omega
      simp only [hidx, ite_eq_right hmod]
      exact congrArg (fun k : Fin m ↦ -δ * signBool (u k)) (Fin.ext (by dsimp; omega))
    have hη_sum : ∀ u : Fin m → Bool, ∑ g : G, η u g = 0 := fun u ↦ by
      rw [← Finset.sum_subset (Finset.subset_univ Q) fun g _ hg ↦ hη_notMem u hg,
        Finset.sum_image (fun p₁ _ p₂ _ h ↦ hpair_inj h), Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Fintype.sum_bool, hη_true, hη_false]; ring
    have hη_abs_sum : ∀ u : Fin m → Bool, (1 - α)⁻¹ * ∑ g ∈ Q, |η u g| = ε := fun u ↦ by
      rw [Finset.sum_image (fun p₁ _ p₂ _ h ↦ hpair_inj h), Fintype.sum_prod_type]
      have hpt (j : Fin m) : ∑ b : Bool, |η u (pairFun (j, b))| = 2 * δ := by
        rw [Fintype.sum_bool, hη_true, hη_false, abs_mul, abs_signBool, mul_one,
          abs_mul, abs_signBool, mul_one, abs_neg, abs_of_nonneg hδ_nn]; ring
      simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [δ]; field_simp [h1α.ne', hm_real_pos.ne']
    have hη_inner : ∀ u u' : Fin m → Bool,
        4 * (Fintype.card G : ℝ) * ∑ g : G, η u g * η u' g =
          (8 * (Fintype.card G : ℝ) * δ ^ 2) * ∑ j : Fin m, signBool (u j) * signBool (u' j) := by
      intro u u'
      have hsum_Q : ∑ g : G, η u g * η u' g =
          2 * δ ^ 2 * ∑ j : Fin m, signBool (u j) * signBool (u' j) := by
        rw [← Finset.sum_subset (Finset.subset_univ Q) fun g _ hg ↦ by
            rw [hη_notMem u hg, zero_mul],
          Finset.sum_image (fun p₁ _ p₂ _ h ↦ hpair_inj h), Fintype.sum_prod_type]
        have hpt (j : Fin m) : ∑ b : Bool, η u (pairFun (j, b)) * η u' (pairFun (j, b)) =
            2 * δ ^ 2 * (signBool (u j) * signBool (u' j)) := by
          rw [Fintype.sum_bool, hη_true, hη_false, hη_true, hη_false]; ring
        simp_rw [hpt, ← Finset.mul_sum]
      rw [hsum_Q]; ring
    have hrhs : (m : ℝ) * ((n : ℝ) * (8 * (Fintype.card G : ℝ) * δ ^ 2)) ^ 2 / 2 ≤
        128 * (1 - α) * (n : ℝ) ^ 2 * ε ^ 4 / (α ^ 4 * Fintype.card G) := by
      have hα_pow : α ^ 4 ≤ 1 := pow_le_one₀ hα_pos.le hα_lt.le
      have hlhs_eq : (m : ℝ) * ((n : ℝ) * (8 * (Fintype.card G : ℝ) * δ ^ 2)) ^ 2 / 2 =
          2 * (1 - α) ^ 4 * (n : ℝ) ^ 2 * (Fintype.card G : ℝ) ^ 2 * ε ^ 4 / (m : ℝ) ^ 3 := by
        dsimp [δ]; field_simp [hm_real_pos.ne']; ring
      have hm3 : (1 - α) ^ 3 * (Fintype.card G : ℝ) ^ 3 / 64 ≤ (m : ℝ) ^ 3 := by
        have h := pow_le_pow_left₀ (by positivity) hm_quarter 3
        rwa [div_pow, mul_pow, show (4 : ℝ) ^ 3 = 64 by norm_num] at h
      have hmid_eq : 2 * (1 - α) ^ 4 * (n : ℝ) ^ 2 * (Fintype.card G : ℝ) ^ 2 * ε ^ 4 /
            ((1 - α) ^ 3 * (Fintype.card G : ℝ) ^ 3 / 64) =
          128 * (1 - α) * (n : ℝ) ^ 2 * ε ^ 4 / Fintype.card G := by
        field_simp [h1α.ne', hcard_pos.ne']; ring
      have h128_le : 128 * (1 - α) * (n : ℝ) ^ 2 * ε ^ 4 / Fintype.card G ≤
          128 * (1 - α) * (n : ℝ) ^ 2 * ε ^ 4 / (α ^ 4 * Fintype.card G) := by
        rw [div_le_div_iff₀ hcard_pos (by positivity)]
        calc 128 * (1 - α) * (n : ℝ) ^ 2 * ε ^ 4 * (α ^ 4 * Fintype.card G)
            ≤ 128 * (1 - α) * (n : ℝ) ^ 2 * ε ^ 4 * (1 * Fintype.card G) := by gcongr
          _ = 128 * (1 - α) * (n : ℝ) ^ 2 * ε ^ 4 * Fintype.card G := by ring
      rw [hlhs_eq]
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hm3).trans
        (hmid_eq.le.trans h128_le)
    let P : (Fin m → Bool) → PMF (AuditOutcome X G) :=
      fun u ↦ cvarConversePerturbPMF x₀ (η u) (hη u)
    refine ⟨P₀, m, P, groupMarginal_cvarConverseNullPMF x₀,
      fun u ↦ groupMarginal_cvarConversePerturbPMF x₀ (η u) (hη u),
      cvarConverseNullPMF_mem_nullRegion x₀ α,
      fun u ↦ cvarConversePerturbPMF_mem_altRegion x₀ (η u) (hη u) (hη_sum u) hα_lt hQ_mem
        (hη_abs_sum u).ge,
      fun u ↦ by rw [sum_ite_label_eq_one fun _ hl ↦
        cvarConversePerturbPMF_toReal_eq_zero x₀ (η u) (hη u) (fun h ↦ hl h.2)]; exact zero_lt_one,
      by rw [sum_ite_label_eq_one fun _ hl ↦
        cvarConverseNullPMF_toReal_eq_zero x₀ (fun h ↦ hl h.2)]; exact zero_lt_one,
      fun hy₀ ↦ condLabelPMF_cvarConverseNullPMF x₀ hy₀,
      fun u hy₁ ↦ condLabelPMF_cvarConversePerturbPMF x₀ (η u) (hη u) hy₁,
      chiSq_perturb_rademacher_bound x₀ n m η hη _ _ hη_inner hrhs⟩
  · rw [not_le] at htwo
    have hcard_ge2 : 2 ≤ Fintype.card G := by
      by_contra hlt2; rw [not_le] at hlt2
      have hcard1 : Fintype.card G = 1 := Nat.le_antisymm (by omega) Fintype.card_pos
      rw [hcard1, Nat.cast_one, inv_one, sub_self] at hα_le; linarith
    have hcard_sub_pos : (0 : ℝ) < (Fintype.card G : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (Fintype.card G : ℝ) := mod_cast hcard_ge2; linarith
    obtain ⟨g₀⟩ := ‹Nonempty G›
    let δ : ℝ := (1 - α) * ε
    have hδ_nn : 0 ≤ δ := by positivity
    have hδ_le : δ ≤ (Fintype.card G : ℝ)⁻¹ / 2 := by
      have h1α_lt : 1 - α < 2 / (Fintype.card G : ℝ) := (lt_div_iff₀ hcard_pos).mpr htwo
      calc δ = (1 - α) * ε := rfl
        _ ≤ (2 / (Fintype.card G : ℝ)) * (1 / 4 : ℝ) := by gcongr
        _ = (Fintype.card G : ℝ)⁻¹ / 2 := by ring
    let η : (Fin 1 → Bool) → G → ℝ := fun u g ↦
      (if g = g₀ then δ else -(δ / ((Fintype.card G : ℝ) - 1))) * signBool (u 0)
    have hη : ∀ u g, |η u g| ≤ (Fintype.card G : ℝ)⁻¹ / 2 := fun u g ↦ by
      dsimp [η]; rw [abs_mul, abs_signBool, mul_one]; split_ifs
      · rwa [abs_of_nonneg hδ_nn]
      · rw [abs_neg, abs_of_nonneg (div_nonneg hδ_nn hcard_sub_pos.le)]
        have hsub_ge : (1 : ℝ) ≤ (Fintype.card G : ℝ) - 1 := by
          have : (2 : ℝ) ≤ Fintype.card G := mod_cast hcard_ge2; linarith
        exact (div_le_self hδ_nn hsub_ge).trans hδ_le
    have hη_sum : ∀ u : Fin 1 → Bool, ∑ g : G, η u g = 0 := fun u ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ g₀)]
      have hrest : ∑ g ∈ Finset.univ.erase g₀, η u g =
          ((Fintype.card G : ℝ) - 1) * (-(δ / ((Fintype.card G : ℝ) - 1)) * signBool (u 0)) := by
        rw [Finset.sum_congr rfl fun g hg ↦ show η u g =
              -(δ / ((Fintype.card G : ℝ) - 1)) * signBool (u 0) by
              simp [η, Finset.ne_of_mem_erase hg],
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ g₀), Finset.card_univ,
          nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card G), Nat.cast_one]
      rw [hrest, show η u g₀ = δ * signBool (u 0) by simp [η]]
      field_simp [hcard_sub_pos.ne']; ring
    have hQ_mem : ({g₀} : Finset G) ∈ cvarFeasibleSubsets (uniformGroupWeights G) α := by
      rw [mem_cvarFeasibleSubsets_iff, Finset.sum_singleton, uniformGroupWeights_apply]
      linarith
    have hη_abs_sum : ∀ u : Fin 1 → Bool, (1 - α)⁻¹ * ∑ g ∈ ({g₀} : Finset G), |η u g| = ε :=
      fun u ↦ by
      rw [Finset.sum_singleton]; simp only [η, ↓reduceIte, abs_mul, abs_signBool, mul_one,
        abs_of_nonneg hδ_nn]
      dsimp [δ]; field_simp [h1α.ne']
    have hη_inner : ∀ u u' : Fin 1 → Bool,
        4 * (Fintype.card G : ℝ) * ∑ g : G, η u g * η u' g =
          (4 * (Fintype.card G : ℝ) ^ 2 * δ ^ 2 / ((Fintype.card G : ℝ) - 1)) *
            ∑ i : Fin 1, signBool (u i) * signBool (u' i) := fun u u' ↦ by
      have hsum : ∑ g : G, η u g * η u' g =
          δ ^ 2 * ((Fintype.card G : ℝ) / ((Fintype.card G : ℝ) - 1)) *
            (signBool (u 0) * signBool (u' 0)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ g₀)]
        have hrest : ∑ g ∈ Finset.univ.erase g₀, η u g * η u' g =
            ((Fintype.card G : ℝ) - 1) *
              ((δ / ((Fintype.card G : ℝ) - 1)) ^ 2 * (signBool (u 0) * signBool (u' 0))) := by
          rw [Finset.sum_congr rfl fun g hg ↦ show η u g * η u' g =
                (δ / ((Fintype.card G : ℝ) - 1)) ^ 2 * (signBool (u 0) * signBool (u' 0)) by
                simp [η, Finset.ne_of_mem_erase hg]; ring,
            Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ g₀), Finset.card_univ,
            nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card G), Nat.cast_one]
        rw [hrest, show η u g₀ * η u' g₀ = δ ^ 2 * (signBool (u 0) * signBool (u' 0)) by
          simp [η]; ring]
        field_simp [hcard_sub_pos.ne']; ring
      rw [hsum, Fin.sum_univ_one]; field_simp [hcard_sub_pos.ne']
    have hrhs : ((1 : ℕ) : ℝ) *
          ((n : ℝ) * (4 * (Fintype.card G : ℝ) ^ 2 * δ ^ 2 / ((Fintype.card G : ℝ) - 1))) ^ 2 / 2 ≤
        128 * (1 - α) * (n : ℝ) ^ 2 * ε ^ 4 / (α ^ 4 * Fintype.card G) := by
      have hcoef : ((1 - α) * (Fintype.card G : ℝ)) ^ 3 *
          ((Fintype.card G : ℝ) / ((Fintype.card G : ℝ) - 1)) ^ 2 * α ^ 4 ≤ 16 := by
        have hcube : ((1 - α) * (Fintype.card G : ℝ)) ^ 3 ≤ 8 :=
          (pow_le_pow_left₀ (by positivity) htwo.le 3).trans_eq (by norm_num)
        rcases show Fintype.card G = 2 ∨ Fintype.card G = 3 ∨ 4 ≤ Fintype.card G by omega with
          hG2 | hG3 | hG4
        · have hα2 : α ≤ 1 / 2 := by rw [hG2] at hα_le; norm_num at hα_le; exact hα_le
          have hα4 : α ^ 4 ≤ (1 / 2 : ℝ) ^ 4 := pow_le_pow_left₀ hα_pos.le hα2 4
          have hrat : ((Fintype.card G : ℝ) / ((Fintype.card G : ℝ) - 1)) ^ 2 = 4 := by
            rw [hG2]; norm_num
          rw [hrat]
          calc ((1 - α) * (Fintype.card G : ℝ)) ^ 3 * 4 * α ^ 4
              ≤ 8 * 4 * (1 / 2 : ℝ) ^ 4 := by gcongr
            _ ≤ 16 := by norm_num
        · have hα3 : α ≤ 2 / 3 := by rw [hG3] at hα_le; norm_num at hα_le; exact hα_le
          have hα4 : α ^ 4 ≤ (2 / 3 : ℝ) ^ 4 := pow_le_pow_left₀ hα_pos.le hα3 4
          have hrat : ((Fintype.card G : ℝ) / ((Fintype.card G : ℝ) - 1)) ^ 2 = 9 / 4 := by
            rw [hG3]; norm_num
          rw [hrat]
          calc ((1 - α) * (Fintype.card G : ℝ)) ^ 3 * (9 / 4) * α ^ 4
              ≤ 8 * (9 / 4) * (2 / 3 : ℝ) ^ 4 := by gcongr
            _ ≤ 16 := by norm_num
        · have hG4' : (4 : ℝ) ≤ Fintype.card G := mod_cast hG4
          have hrat1 : (Fintype.card G : ℝ) / ((Fintype.card G : ℝ) - 1) ≤ 4 / 3 :=
            (div_le_div_iff₀ hcard_sub_pos (by norm_num)).mpr (by linarith)
          have hrat2 : ((Fintype.card G : ℝ) / ((Fintype.card G : ℝ) - 1)) ^ 2 ≤ 16 / 9 :=
            (pow_le_pow_left₀ (by positivity) hrat1 2).trans_eq (by norm_num)
          have hα4 : α ^ 4 ≤ 1 := pow_le_one₀ hα_pos.le hα_lt.le
          have h1 : ((1 - α) * (Fintype.card G : ℝ)) ^ 3 *
              ((Fintype.card G : ℝ) / ((Fintype.card G : ℝ) - 1)) ^ 2 ≤ 128 / 9 := by nlinarith
          nlinarith [pow_nonneg (by positivity : 0 ≤ (1 - α) * (Fintype.card G : ℝ)) 3,
            sq_nonneg ((Fintype.card G : ℝ) / ((Fintype.card G : ℝ) - 1)),
            pow_nonneg hα_pos.le 4]
      have hlhs_eq : ((1 : ℕ) : ℝ) *
            ((n : ℝ) * (4 * (Fintype.card G : ℝ) ^ 2 * δ ^ 2 /
              ((Fintype.card G : ℝ) - 1))) ^ 2 / 2 =
          8 * (((1 - α) * (Fintype.card G : ℝ)) ^ 3 *
              ((Fintype.card G : ℝ) / ((Fintype.card G : ℝ) - 1)) ^ 2 * α ^ 4) *
            (1 - α) * (n : ℝ) ^ 2 * ε ^ 4 / (α ^ 4 * Fintype.card G) := by
        dsimp [δ]; field_simp [hα_pos.ne', hcard_pos.ne', hcard_sub_pos.ne']; ring
      rw [hlhs_eq]
      exact div_le_div_of_nonneg_right (by
        have : 8 * (((1 - α) * (Fintype.card G : ℝ)) ^ 3 *
            ((Fintype.card G : ℝ) / ((Fintype.card G : ℝ) - 1)) ^ 2 * α ^ 4) ≤ 128 := by linarith
        calc 8 * (((1 - α) * (Fintype.card G : ℝ)) ^ 3 *
                ((Fintype.card G : ℝ) / ((Fintype.card G : ℝ) - 1)) ^ 2 * α ^ 4) *
              (1 - α) * (n : ℝ) ^ 2 * ε ^ 4
            ≤ 128 * (1 - α) * (n : ℝ) ^ 2 * ε ^ 4 := by
              gcongr
          _ = _ := by ring) (by positivity)
    let P : (Fin 1 → Bool) → PMF (AuditOutcome X G) :=
      fun u ↦ cvarConversePerturbPMF x₀ (η u) (hη u)
    refine ⟨P₀, 1, P, groupMarginal_cvarConverseNullPMF x₀,
      fun u ↦ groupMarginal_cvarConversePerturbPMF x₀ (η u) (hη u),
      cvarConverseNullPMF_mem_nullRegion x₀ α,
      fun u ↦ cvarConversePerturbPMF_mem_altRegion x₀ (η u) (hη u) (hη_sum u) hα_lt hQ_mem
        (hη_abs_sum u).ge,
      fun u ↦ by rw [sum_ite_label_eq_one fun _ hl ↦
        cvarConversePerturbPMF_toReal_eq_zero x₀ (η u) (hη u) (fun h ↦ hl h.2)]; exact zero_lt_one,
      by rw [sum_ite_label_eq_one fun _ hl ↦
        cvarConverseNullPMF_toReal_eq_zero x₀ (fun h ↦ hl h.2)]; exact zero_lt_one,
      fun hy₀ ↦ condLabelPMF_cvarConverseNullPMF x₀ hy₀,
      fun u hy₁ ↦ condLabelPMF_cvarConversePerturbPMF x₀ (η u) (hη u) hy₁,
      chiSq_perturb_rademacher_bound x₀ n 1 η hη _ _ hη_inner hrhs⟩

end IngsterSuslinaChiSq

section GeneralizedLeCamConverse

private lemma pmf_measureReal_setOf_true {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (p : PMF Ω) (ψ : Ω → Bool) :
    (p.toMeasure).real {ω | ψ ω = true} = ∑ ω : Ω, if ψ ω = true then (p ω).toReal else 0 := by
  rw [Measure.real, PMF.toMeasure_apply_fintype, ENNReal.toReal_sum fun ω _ ↦
    ne_top_of_le_ne_top (PMF.apply_ne_top _ _) (Set.indicator_apply_le fun _ ↦ le_rfl)]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hω : ψ ω = true
  · rw [Set.indicator_of_mem hω, ite_eq_left hω]
  · rw [Set.indicator_of_notMem hω, ite_eq_right hω, ENNReal.toReal_zero]

/-- **Generalized Le Cam Lemma (`eq:prob_error_to_chi`, Polyanskiy–Wu)**:
For any finite hypothesis family `{P_u}_{u ∈ U}`, null distribution `P₀`, and decision rule `ψ`,
whenever `χ²(𝔼_u[P_u^n] ‖ P₀^n) < ∞`,
`1 - (1 / 2) √(χ²(𝔼_u[P_u^n] ‖ P₀^n)) ≤ 2 |U|⁻¹ ∑_{u ∈ U} P_error(P₀, P_u; ψ)`. -/
theorem two_mul_inf_error_ge_one_sub_half_sqrt_chiSqDiv
    {Z U : Type*} [Fintype Z] [Fintype U] [Nonempty U]
    (P₀ : PMF Z) (P : U → PMF Z) (n : ℕ) (ψ : DecisionRule Z n)
    (hχ : let _ : MeasurableSpace (Fin n → Z) := ⊤
      chiSqDiv (mixProductPMF P n).toMeasure (iidProductPMF P₀ n).toMeasure ≠ ∞) :
    let _ : MeasurableSpace (Fin n → Z) := ⊤
    1 - (1 / 2 : ℝ) *
        Real.sqrt (chiSqDiv (mixProductPMF P n).toMeasure (iidProductPMF P₀ n).toMeasure).toReal ≤
      2 * (Fintype.card U : ℝ)⁻¹ * ∑ u : U, testErrorProb P₀ (P u) n ψ := by
  let mΩ : MeasurableSpace (Fin n → Z) := ⊤
  let μ := (mixProductPMF P n).toMeasure; let ν := (iidProductPMF P₀ n).toMeasure
  have hms : MeasurableSingletonClass (Fin n → Z) := ⟨fun _ ↦ trivial⟩
  let A : Set (Fin n → Z) := {ω | ψ ω = true}
  have htv_event : μ A ≤ ν A + etvDist μ ν / 2 :=
    ((etvDist_le_two_mul_iff (μ := μ) (ν := ν) (by simp)).mp
      (by rw [ENNReal.mul_div_cancel (by norm_num) (by simp)])) A trivial
  have htv_real : μ.real A ≤ ν.real A + tvDist μ ν / 2 := by
    have hdiv_ne : etvDist μ ν / 2 ≠ ∞ := ENNReal.div_ne_top (etvDist_ne_top μ ν) (by norm_num)
    have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν A, hdiv_ne⟩) htv_event
    rwa [ENNReal.toReal_add (measure_ne_top ν A) hdiv_ne, ENNReal.toReal_div, ENNReal.toReal_ofNat]
      at hr
  have htv_sqrt : tvDist μ ν ≤ Real.sqrt (chiSqDiv μ ν).toReal := by
    have hr := ENNReal.toReal_mono hχ (etvDist_sq_le_chiSqDiv (μ := μ) (ν := ν))
    rw [ENNReal.toReal_pow, ← tvDist] at hr; exact Real.le_sqrt_of_sq_le hr
  have hνA : ν.real A = ∑ ω : Fin n → Z, if ψ ω = true then (iidProductPMF P₀ n ω).toReal else 0 :=
    pmf_measureReal_setOf_true (iidProductPMF P₀ n) ψ
  have hμA : μ.real A = (Fintype.card U : ℝ)⁻¹ *
      ∑ u : U, ∑ ω : Fin n → Z, if ψ ω = true then (iidProductPMF (P u) n ω).toReal else 0 := by
    rw [pmf_measureReal_setOf_true (mixProductPMF P n) ψ]
    simp_rw [fun ω : Fin n → Z ↦ show
        (if ψ ω = true then (mixProductPMF P n ω).toReal else 0) = (Fintype.card U : ℝ)⁻¹ *
          ∑ u : U, if ψ ω = true then (iidProductPMF (P u) n ω).toReal else 0 by
      by_cases hω : ψ ω = true
      · simp [hω, mixProductPMF_toReal_apply, iidProductPMF_apply, ENNReal.toReal_prod]
      · simp [hω], ← Finset.mul_sum]
    exact congrArg ((Fintype.card U : ℝ)⁻¹ * ·) Finset.sum_comm
  have hcardU : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsub : ∀ u : U, (∑ ω, if ψ ω = false then (iidProductPMF (P u) n ω).toReal else 0) =
      1 - ∑ ω, if ψ ω = true then (iidProductPMF (P u) n ω).toReal else 0 := fun u ↦ by
    have htot : (∑ ω : Fin n → Z, ((if ψ ω = true then (iidProductPMF (P u) n ω).toReal else 0) +
        (if ψ ω = false then (iidProductPMF (P u) n ω).toReal else 0))) = 1 := by
      simp_rw [fun ω ↦ show (if ψ ω = true then (iidProductPMF (P u) n ω).toReal else 0) +
          (if ψ ω = false then (iidProductPMF (P u) n ω).toReal else 0) =
          (iidProductPMF (P u) n ω).toReal by cases ψ ω <;> simp]
      exact (iidProductPMF (P u) n).sum_toReal_eq_one
    rw [Finset.sum_add_distrib] at htot; linarith
  have herr_sum : 2 * (Fintype.card U : ℝ)⁻¹ * ∑ u : U, testErrorProb P₀ (P u) n ψ =
      ν.real A + (1 - μ.real A) := by
    simp_rw [testErrorProb_def, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hsub, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]; rw [hνA, hμA]; field_simp [hcardU]
  linarith

private lemma sample_complexity_of_chi_bound {G : Type*} [Fintype G] [Nonempty G]
    {α ε : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1 - (Fintype.card G : ℝ)⁻¹)
    (hε_pos : 0 < ε) (n : ℕ) {chiVal : ℝ}
    (hcam : 1 - (1 / 2 : ℝ) * Real.sqrt chiVal ≤ 2 * (1 / 100 : ℝ))
    (hchi : chiVal ≤
      Real.exp (128 * (1 - α) * (n : ℝ) ^ 2 * ε ^ 4 / (α ^ 4 * Fintype.card G)) - 1) :
    Real.sqrt (Real.log (1 + 4 * (49 / 25 : ℝ) ^ 2) / 256) * α ^ 2 *
        Real.sqrt (Fintype.card G) / (Real.sqrt (1 - α) * ε ^ 2) ≤ n := by
  have hcard_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have h1α : 0 < 1 - α := sub_pos.mpr (lt_of_le_of_lt hα_le (sub_lt_self 1 (inv_pos.mpr hcard_pos)))
  let E := Real.exp (128 * (1 - α) * (n : ℝ) ^ 2 * ε ^ 4 / (α ^ 4 * Fintype.card G)) - 1
  have hsq_E : (49 / 25 : ℝ) ^ 2 ≤ E := by
    have h49 : (49 / 25 : ℝ) ≤ Real.sqrt E := by have := Real.sqrt_le_sqrt hchi; linarith
    exact (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 49 / 25) h49 2).trans_eq
      (Real.sq_sqrt (sub_nonneg.mpr (Real.one_le_exp (by positivity))))
  have hlog : Real.log (1 + 4 * (49 / 25 : ℝ) ^ 2) ≤
      256 * (1 - α) * (n : ℝ) ^ 2 * ε ^ 4 / (α ^ 4 * Fintype.card G) := by
    refine (Real.log_le_iff_le_exp (by norm_num)).mpr ?_
    have h1 : (1 + (49 / 25 : ℝ) ^ 2) ^ 2 ≤
        (Real.exp (128 * (1 - α) * (n : ℝ) ^ 2 * ε ^ 4 / (α ^ 4 * Fintype.card G))) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    rw [← Real.exp_nat_mul] at h1
    calc 1 + 4 * (49 / 25 : ℝ) ^ 2 ≤ (1 + (49 / 25 : ℝ) ^ 2) ^ 2 := by norm_num
      _ ≤ Real.exp (2 * (128 * (1 - α) * (n : ℝ) ^ 2 * ε ^ 4 / (α ^ 4 * Fintype.card G))) := h1
      _ = Real.exp (256 * (1 - α) * (n : ℝ) ^ 2 * ε ^ 4 / (α ^ 4 * Fintype.card G)) := by
          congr 1; ring
  let lhs := Real.sqrt (Real.log (1 + 4 * (49 / 25 : ℝ) ^ 2) / 256) * α ^ 2 *
    Real.sqrt (Fintype.card G) / (Real.sqrt (1 - α) * ε ^ 2)
  have hlhs_sq : lhs ^ 2 ≤ (n : ℝ) ^ 2 := by
    have hlhs_eq : lhs ^ 2 = Real.log (1 + 4 * (49 / 25 : ℝ) ^ 2) / 256 * α ^ 4 *
        Fintype.card G / ((1 - α) * ε ^ 4) := by
      dsimp [lhs]; rw [div_pow, mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)),
        Real.sq_sqrt hcard_pos.le, Real.sq_sqrt h1α.le]; ring
    rw [hlhs_eq, div_le_iff₀ (by positivity)]
    have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < α ^ 4 * Fintype.card G)).mp hlog; nlinarith
  have hres := Real.le_sqrt_of_sq_le hlhs_sq; rwa [Real.sqrt_sq (Nat.cast_nonneg n)] at hres

private lemma sample_complexity_of_pointwise_error {X G : Type*}
    [Fintype X] [Fintype G] [Nonempty G]
    {α ε : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1 - (Fintype.card G : ℝ)⁻¹) (hε_pos : 0 < ε) (n : ℕ)
    (P₀ : PMF (AuditOutcome X G)) (k : ℕ) (P : (Fin k → Bool) → PMF (AuditOutcome X G))
    (ψ : DecisionRule (AuditOutcome X G) n)
    (hχ_ne : let _ : MeasurableSpace (Fin n → AuditOutcome X G) := ⊤
      chiSqDiv (mixProductPMF P n).toMeasure (iidProductPMF P₀ n).toMeasure ≠ ∞)
    (hχ_128 : let _ : MeasurableSpace (Fin n → AuditOutcome X G) := ⊤
      (chiSqDiv (mixProductPMF P n).toMeasure (iidProductPMF P₀ n).toMeasure).toReal ≤
        Real.exp (128 * (1 - α) * (n : ℝ) ^ 2 * ε ^ 4 / (α ^ 4 * Fintype.card G)) - 1)
    (hpt : ∀ u : Fin k → Bool, testErrorProb P₀ (P u) n ψ ≤ 1 / 100) :
    Real.sqrt (Real.log (1 + 4 * (49 / 25 : ℝ) ^ 2) / 256) * α ^ 2 *
        Real.sqrt (Fintype.card G) / (Real.sqrt (1 - α) * ε ^ 2) ≤ n := by
  classical
  let _ : MeasurableSpace (Fin n → AuditOutcome X G) := ⊤
  have hle_cam := two_mul_inf_error_ge_one_sub_half_sqrt_chiSqDiv P₀ P n ψ hχ_ne
  dsimp only at hle_cam hχ_128
  have herr_avg : (Fintype.card (Fin k → Bool) : ℝ)⁻¹ *
      ∑ u : Fin k → Bool, testErrorProb P₀ (P u) n ψ ≤ 1 / 100 :=
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ hpt u) (by positivity)).trans_eq
      (by simp)
  exact sample_complexity_of_chi_bound hα_pos hα_le hε_pos n (by linarith) hχ_128

/-- **Theorem (`thm:converse_CVaR`, Statistical Parity)**:
For uniform group weights `w_g = |𝒢|⁻¹`, `α ∈ (0, 1 - |𝒢|⁻¹]`, `ε ∈ (0, 1 / 4]`, any composite
test `ψ` over uniform-marginal distributions achieving average error at most `1 / 100` across
`nullRegion` and `altRegion · ε` must use at least
`n ≥ √(log (1 + 4 (49/25)²) / 256) · α² √|𝒢| / (√(1 - α) · ε²)` i.i.d. samples. -/
theorem thm_converse_cvar_sample_complexity {X G : Type*}
    [Fintype X] [Nonempty X] [Fintype G] [Nonempty G]
    {α ε : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1 - (Fintype.card G : ℝ)⁻¹)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) (n : ℕ)
    (h_test : ∃ ψ : DecisionRule (AuditOutcome X G) n,
      ∀ P₀ : PMF (AuditOutcome X G),
        (∀ g : G, groupMarginal P₀ AuditOutcome.group g = (Fintype.card G : ℝ)⁻¹) →
        P₀ ∈ nullRegion (fun μ ↦ cvarFairness α (uniformGroupWeights G) μ
          AuditOutcome.group predIndicator) →
      ∀ P₁ : PMF (AuditOutcome X G),
        (∀ g : G, groupMarginal P₁ AuditOutcome.group g = (Fintype.card G : ℝ)⁻¹) →
        P₁ ∈ altRegion (fun μ ↦ cvarFairness α (uniformGroupWeights G) μ
          AuditOutcome.group predIndicator) ε →
        testErrorProb P₀ P₁ n ψ ≤ 1 / 100) :
    Real.sqrt (Real.log (1 + 4 * (49 / 25 : ℝ) ^ 2) / 256) * α ^ 2 *
        Real.sqrt (Fintype.card G) / (Real.sqrt (1 - α) * ε ^ 2) ≤ n := by
  obtain ⟨ψ, hψ⟩ := h_test
  obtain ⟨P₀, k, P, hm₀, hm₁, hP₀, hP₁, _, _, _, _, hχ_ne, hχ_128⟩ :=
    lem_main_chi_bound_cvar (X := X) (G := G) hα_pos hα_le hε_pos hε_le n
  exact sample_complexity_of_pointwise_error hα_pos hα_le hε_pos n P₀ k P ψ hχ_ne hχ_128
    fun u ↦ hψ P₀ hm₀ hP₀ (P u) (hm₁ u) (hP₁ u)

/-- **Theorem (`thm:converse_CVaR`, Equal Opportunity)**:
Analogous sample-complexity lower bound when CVaR fairness and i.i.d. testing are evaluated on
the conditioned distributions `condLabelPMF P false ·` (`eg:equal_opportunity`), proved via the
same mixture family since `P₀(Y = 0) = P_u(Y = 0) = 1`. -/
theorem thm_converse_cvar_sample_complexity_eo {X G : Type*}
    [Fintype X] [Nonempty X] [Fintype G] [Nonempty G]
    {α ε : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1 - (Fintype.card G : ℝ)⁻¹)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) (n : ℕ)
    (h_test : ∃ ψ : DecisionRule (AuditOutcome X G) n,
      ∀ (P₀ : PMF (AuditOutcome X G))
        (hy₀ : 0 < ∑ z : AuditOutcome X G, if z.label = false then (P₀ z).toReal else 0),
        (∀ g : G, groupMarginal (condLabelPMF P₀ false hy₀) AuditOutcome.group g =
          (Fintype.card G : ℝ)⁻¹) →
        condLabelPMF P₀ false hy₀ ∈ nullRegion (fun μ ↦
          cvarFairness α (uniformGroupWeights G) μ AuditOutcome.group predIndicator) →
      ∀ (P₁ : PMF (AuditOutcome X G))
        (hy₁ : 0 < ∑ z : AuditOutcome X G, if z.label = false then (P₁ z).toReal else 0),
        (∀ g : G, groupMarginal (condLabelPMF P₁ false hy₁) AuditOutcome.group g =
          (Fintype.card G : ℝ)⁻¹) →
        condLabelPMF P₁ false hy₁ ∈ altRegion (fun μ ↦
          cvarFairness α (uniformGroupWeights G) μ AuditOutcome.group predIndicator) ε →
        testErrorProb (condLabelPMF P₀ false hy₀) (condLabelPMF P₁ false hy₁) n ψ ≤ 1 / 100) :
    Real.sqrt (Real.log (1 + 4 * (49 / 25 : ℝ) ^ 2) / 256) * α ^ 2 *
        Real.sqrt (Fintype.card G) / (Real.sqrt (1 - α) * ε ^ 2) ≤ n := by
  obtain ⟨ψ, hψ⟩ := h_test
  obtain ⟨P₀, k, P, hm₀, hm₁, hP₀, hP₁, hy₁, hy₀, hcond₀, hcond₁, hχ_ne, hχ_128⟩ :=
    lem_main_chi_bound_cvar (X := X) (G := G) hα_pos hα_le hε_pos hε_le n
  exact sample_complexity_of_pointwise_error hα_pos hα_le hε_pos n P₀ k P ψ hχ_ne hχ_128
    fun u ↦ by
      have h := hψ P₀ hy₀ (by rw [hcond₀]; exact hm₀) (by rw [hcond₀]; exact hP₀)
        (P u) (hy₁ u) (by rw [hcond₁]; exact hm₁ u) (by rw [hcond₁]; exact hP₁ u)
      rwa [hcond₀, hcond₁] at h

end GeneralizedLeCamConverse

end Papers.arxiv_2312_03867
