module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr A. Borodin, Eva Kopecká, "Convergence
   of remote projections onto convex sets", arXiv:2312.17574, https://arxiv.org/abs/2312.17574.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.WeakGreedy
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Stage State Machine and Rotation Atoms for Temlyakov's Necessity Construction

This module builds the `ℓ₂(ℕ)` helpers, index encoding, algebraic stage state machine, potential
function estimates, and rotation/stage vectors used in the proof of Temlyakov's necessity theorem
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2312.17574».L2Nat`, `Papers.«arxiv-2312.17574».eNat`
* `Papers.«arxiv-2312.17574».StageState`, `Papers.«arxiv-2312.17574».ValidState`,
  `Papers.«arxiv-2312.17574».stageSeq`
* `Papers.«arxiv-2312.17574».quadVec`, `Papers.«arxiv-2312.17574».rotAtom`,
  `Papers.«arxiv-2312.17574».stageVec`
-/

public section
noncomputable section

namespace Papers.arxiv_2312_17574

open Filter Set
open scoped InnerProductSpace Topology

/-! ### 1. Basic `ℓ₂(ℕ)` Helpers and Attainment Criterion -/

/-- The real Hilbert space `ℓ₂(ℕ)` of square-summable real sequences. -/
abbrev L2Nat : Type := lp (fun _ : ℕ ↦ ℝ) 2

/-- The `k`-th standard orthonormal basis vector of `ℓ₂(ℕ)`. -/
def eNat (k : ℕ) : L2Nat := lp.single 2 k (1 : ℝ)

@[simp]
lemma eNat_apply (k j : ℕ) : (eNat k : ℕ → ℝ) j = if k = j then 1 else 0 := by
  dsimp [eNat]
  by_cases h : k = j
  · subst h; simp
  · simp [h, Ne.symm h]

lemma inner_eNat (k : ℕ) (x : L2Nat) : ⟪eNat k, x⟫_ℝ = (x : ℕ → ℝ) k := by
  dsimp [eNat]; rw [lp.inner_single_left]; simp

lemma inner_eNat_eNat (j k : ℕ) : ⟪eNat j, eNat k⟫_ℝ = if j = k then 1 else 0 := by
  rw [inner_eNat]; by_cases h : j = k <;> simp [eNat, h]

lemma norm_eNat (k : ℕ) : ‖eNat k‖ = 1 := by
  have hsq : ‖eNat k‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, inner_eNat_eNat]; simp
  nlinarith [norm_nonneg (eNat k)]

lemma ext_eNat {x y : L2Nat} (h : ∀ k, ⟪eNat k, x⟫_ℝ = ⟪eNat k, y⟫_ℝ) : x = y := by
  apply lp.ext; ext k; simpa only [inner_eNat] using h k

lemma isHilbertDictionary_range_eNat :
    InnerProductSpace.IsHilbertDictionary ℝ (Set.range eNat) := by
  rw [InnerProductSpace.isHilbertDictionary_iff_forall_inner_eq_zero]
  exact ⟨by rintro _ ⟨k, rfl⟩; exact norm_eNat k,
    fun f hf ↦ ext_eNat fun k ↦ by rw [hf (eNat k) ⟨k, rfl⟩, inner_zero_right]⟩

lemma exists_max_of_tendsto_cofinite_zero {ι : Type*} {f : ι → ℝ} (hf0 : ∀ i, 0 ≤ f i)
    (hne : Nonempty ι) (hbdd : BddAbove (Set.range f)) (h0 : Tendsto f cofinite (𝓝 0)) :
    ∃ i : ι, f i = sSup (Set.range f) := by
  classical
  set S := sSup (Set.range f)
  obtain ⟨i₀⟩ := hne
  have hrne : (Set.range f).Nonempty := ⟨_, i₀, rfl⟩
  have hS_nn : 0 ≤ S := (hf0 i₀).trans (le_csSup hbdd ⟨i₀, rfl⟩)
  by_cases hS0 : S = 0
  · exact ⟨i₀, le_antisymm (le_csSup hbdd ⟨i₀, rfl⟩) (by rw [hS0]; exact hf0 i₀)⟩
  · have hSpos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    have hfin : {i : ι | ¬ dist (f i) 0 < S / 2}.Finite := by
      simpa only [Filter.eventually_cofinite] using
        (Metric.tendsto_nhds.mp h0) (S / 2) (by linarith)
    have hneS : hfin.toFinset.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hle : S ≤ S / 2 := csSup_le hrne (by
        rintro _ ⟨i, rfl⟩
        have hlt : dist (f i) 0 < S / 2 := by
          by_contra hge
          have hmem : i ∈ hfin.toFinset := hfin.mem_toFinset.mpr hge
          rw [hemp] at hmem; exact Finset.notMem_empty i hmem
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf0 i)] at hlt; exact hlt.le)
      linarith
    obtain ⟨i₁, hi₁_mem, hi₁_max⟩ := Finset.exists_max_image hfin.toFinset f hneS
    have hge_half : S / 2 ≤ f i₁ := by
      have hnot : ¬ dist (f i₁) 0 < S / 2 := hfin.mem_toFinset.mp hi₁_mem
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hf0 i₁), not_lt] at hnot
    refine ⟨i₁, le_antisymm (le_csSup hbdd ⟨i₁, rfl⟩) (csSup_le hrne ?_)⟩
    rintro _ ⟨i, rfl⟩
    by_cases hi : dist (f i) 0 < S / 2
    · rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf0 i)] at hi; exact hi.le.trans hge_half
    · exact hi₁_max i (hfin.mem_toFinset.mpr hi)

lemma tendsto_inner_eNat_zero (y : L2Nat) :
    Tendsto (fun k : ℕ ↦ ‖⟪eNat k, y⟫_ℝ‖) atTop (𝓝 0) := by
  have hsq : Summable (fun k : ℕ ↦ ⟪eNat k, y⟫_ℝ ^ 2) := by
    have hm := lp.memℓp y
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hm
    simpa [inner_eNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hm
  simpa [Function.comp_def, Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using
    (Real.continuous_sqrt.tendsto 0).comp hsq.tendsto_atTop_zero

lemma exists_max_inner_of_range_eNat (y : L2Nat) :
    ∃ k : ℕ, ‖⟪eNat k, y⟫_ℝ‖ = sSup ((fun u ↦ ‖⟪u, y⟫_ℝ‖) '' Set.range eNat) := by
  have hrange : (fun u ↦ ‖⟪u, y⟫_ℝ‖) '' Set.range eNat =
      Set.range (fun k : ℕ ↦ ‖⟪eNat k, y⟫_ℝ‖) := by rw [← Set.range_comp]; rfl
  rw [hrange]
  exact exists_max_of_tendsto_cofinite_zero (fun _ ↦ norm_nonneg _) ⟨0⟩
    (by rw [← hrange]; exact isHilbertDictionary_range_eNat.bddAbove_norm_inner y)
    (by simpa [Nat.cofinite_eq_atTop] using tendsto_inner_eNat_zero y)

/-! ### 2. Tree Index Encoding, Scale Sequence `tau`, and 2D Rotation Lemma -/

/-- Tree-coordinate index embedding `x ↦ 3 * x + 3` into `ℕ`. -/
def treeIdx (x : ℕ) : ℕ := 3 * x + 3

lemma treeIdx_apply (x : ℕ) : treeIdx x = 3 * x + 3 := by rfl

/-- Dyadic scale sequence `τ(M₀, q) = 1 / (2^q √M₀)` controlling stage thresholds. -/
def tau (M₀ q : ℕ) : ℝ := 1 / ((2 : ℝ) ^ q * Real.sqrt M₀)

lemma tau_zero (M₀ : ℕ) : tau M₀ 0 = 1 / Real.sqrt M₀ := by simp [tau]

lemma tau_pos {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (q : ℕ) : 0 < tau M₀ q := by
  dsimp [tau]; have hMpos : (0 : ℝ) < M₀ := by exact_mod_cast (by omega : 0 < M₀)
  exact one_div_pos.mpr (mul_pos (pow_pos two_pos q) (Real.sqrt_pos.mpr hMpos))

lemma tau_le_quarter {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (q : ℕ) : tau M₀ q ≤ 1 / 4 := by
  dsimp [tau]
  have hsqrt4 : (4 : ℝ) ≤ Real.sqrt M₀ :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)).symm.trans_le
      (Real.sqrt_le_sqrt (by norm_num; exact_mod_cast hM₀))
  exact one_div_le_one_div_of_le (by norm_num)
    (by nlinarith [one_le_pow₀ (a := (2 : ℝ)) (n := q) (by norm_num)])

lemma tau_succ (M₀ q : ℕ) : tau M₀ (q + 1) = tau M₀ q / 2 := by
  dsimp [tau]; rw [pow_succ]; ring

lemma tau_antitone {M₀ : ℕ} (hM₀ : 16 ≤ M₀) : Antitone (tau M₀) :=
  antitone_nat_of_succ_le fun q ↦ by rw [tau_succ]; linarith [tau_pos hM₀ q]

private lemma rot2d_props {τ cu cw bn : ℝ} (hτ : 0 < τ) (hcu : τ / 2 < cu) (hcw : 0 ≤ cw)
    (hsq_le : cu ^ 2 + cw ^ 2 ≤ τ ^ 2) (hbn0 : 0 < bn) (hbn_lt : bn < τ / 8) :
    let ρ := Real.sqrt (cu ^ 2 + cw ^ 2); let s := bn / ρ; let c := Real.sqrt (1 - s ^ 2)
    let cu' := c * (c * cu - s * cw); let cw' := c * (c * cw + s * cu)
    let α := s * (cu / ρ) + c * (cw / ρ); let β := s * (cw / ρ) - c * (cu / ρ)
    0 < ρ ∧ ρ ^ 2 = cu ^ 2 + cw ^ 2 ∧ c ^ 2 = 1 - s ^ 2 ∧ α ^ 2 + β ^ 2 = 1 ∧
    |α| ≤ 1 ∧ |β| ≤ 1 ∧ 0 < cu' ∧ cu' ≤ τ ∧ 0 ≤ cw' ∧ cw' ≤ τ ∧
    cu' ^ 2 + cw' ^ 2 = cu ^ 2 + cw ^ 2 - bn ^ 2 ∧
    cw / ρ + bn / (4 * τ) ≤ cw' / Real.sqrt (cu' ^ 2 + cw' ^ 2) ∧
    cw' / Real.sqrt (cu' ^ 2 + cw' ^ 2) ≤ 1 := by
  intro ρ s c cu' cw' α β
  have hρ_gt : τ / 2 < ρ := (Real.sqrt_sq (by positivity)).symm.trans_lt
    (Real.sqrt_lt_sqrt (by positivity) (by nlinarith))
  have hρpos : 0 < ρ := by linarith
  have hρle : ρ ≤ τ := by rw [← Real.sqrt_sq hτ.le]; exact Real.sqrt_le_sqrt hsq_le
  have hρsq : ρ ^ 2 = cu ^ 2 + cw ^ 2 := Real.sq_sqrt (by positivity)
  have hspos : 0 < s := div_pos hbn0 hρpos
  have hslt : s < 1 / 4 := (div_lt_iff₀ hρpos).mpr (by linarith)
  have hcsq : c ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by nlinarith)
  have hcgt : 3 / 4 < c := (Real.sqrt_sq (by norm_num)).symm.trans_lt
    (Real.sqrt_lt_sqrt (by norm_num) (by nlinarith))
  have hcpos : 0 < c := by linarith
  have hcle1 : c ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg s])
  have hαβ : α ^ 2 + β ^ 2 = 1 := by
    have hcalc : α ^ 2 + β ^ 2 = (s ^ 2 + c ^ 2) * ((cu ^ 2 + cw ^ 2) / ρ ^ 2) := by
      dsimp [α, β]; field_simp [hρpos.ne']; ring
    rw [hcalc, ← hρsq, div_self (pow_ne_zero 2 hρpos.ne'), mul_one]; linarith
  have hα1 : |α| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; linarith [sq_nonneg β]
  have hβ1 : |β| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; linarith [sq_nonneg α]
  have hcw_le : cw ≤ ρ :=
    (Real.sqrt_sq hcw).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg cu]))
  have hcu'_pos : 0 < cu' := mul_pos hcpos <| by
    have h1 := mul_lt_mul hcgt (by linarith : ρ / 2 ≤ cu) (by linarith) hcpos.le
    have h2 := mul_le_mul hslt.le hcw_le hcw (by norm_num : (0 : ℝ) ≤ 1 / 4); linarith
  have hcw'_nn : 0 ≤ cw' :=
    mul_nonneg hcpos.le (add_nonneg (mul_nonneg hcpos.le hcw) (mul_nonneg hspos.le (by linarith)))
  have hsρ : s * ρ = bn := div_mul_cancel₀ _ hρpos.ne'
  have hnorm_sq : cu' ^ 2 + cw' ^ 2 = cu ^ 2 + cw ^ 2 - bn ^ 2 := by
    have h1 : cu' ^ 2 + cw' ^ 2 = c ^ 2 * (c ^ 2 + s ^ 2) * (cu ^ 2 + cw ^ 2) := by
      dsimp [cu', cw']; ring
    have h2 : s ^ 2 * (cu ^ 2 + cw ^ 2) = bn ^ 2 := by rw [← hρsq, ← mul_pow, hsρ]
    rw [h1, show c ^ 2 + s ^ 2 = 1 by linarith, mul_one, hcsq]; linarith
  have hρ'_eq : Real.sqrt (cu' ^ 2 + cw' ^ 2) = c * ρ := by
    rw [hnorm_sq, ← hρsq, show ρ ^ 2 - bn ^ 2 = (c * ρ) ^ 2 by rw [mul_pow, hcsq, ← hsρ]; ring,
      Real.sqrt_sq (mul_nonneg hcpos.le hρpos.le)]
  have hcu'_le : cu' ≤ τ := (Real.sqrt_sq hcu'_pos.le).symm.trans_le
    ((Real.sqrt_le_sqrt (by linarith [sq_nonneg cw', sq_nonneg bn])).trans_eq (Real.sqrt_sq hτ.le))
  have hcw'_le : cw' ≤ τ := (Real.sqrt_sq hcw'_nn).symm.trans_le
    ((Real.sqrt_le_sqrt (by linarith [sq_nonneg cu', sq_nonneg bn])).trans_eq (Real.sqrt_sq hτ.le))
  have hratio_inc : cw / ρ + bn / (4 * τ) ≤ cw' / Real.sqrt (cu' ^ 2 + cw' ^ 2) := by
    rw [hρ'_eq, show cw' / (c * ρ) = (c * cw + s * cu) / ρ by
      dsimp [cw']; field_simp [hcpos.ne', hρpos.ne']]
    have h1mc : 1 - c ≤ s / 4 := by
      have hprod : (1 - c) * (1 + c) = s ^ 2 := by linarith
      have h1 : 1 - c ≤ (1 - c) * (1 + c) := by
        simpa using mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 1 + c by linarith)
          (show (0 : ℝ) ≤ 1 - c by linarith)
      nlinarith
    have ha : s / 2 ≤ s * (cu / ρ) := by
      simpa [div_eq_mul_inv] using
        mul_le_mul_of_nonneg_left ((le_div_iff₀ hρpos).mpr (by linarith : (1 / 2 : ℝ) * ρ ≤ cu))
          hspos.le
    have hb : (1 - c) * (cw / ρ) ≤ s / 4 := by
      simpa using mul_le_mul h1mc ((div_le_one hρpos).mpr hcw_le) (div_nonneg hcw hρpos.le)
        (by linarith)
    have h2 : bn / (4 * τ) ≤ s / 4 := by
      dsimp [s]; rw [div_div]; exact div_le_div_of_nonneg_left hbn0.le (by positivity) (by linarith)
    have hid : (c * cw + s * cu) / ρ - cw / ρ = s * (cu / ρ) - (1 - c) * (cw / ρ) := by
      field_simp [hρpos.ne']; ring
    linarith
  have hratio_le1 : cw' / Real.sqrt (cu' ^ 2 + cw' ^ 2) ≤ 1 := by
    rw [div_le_one (by rw [hρ'_eq]; positivity)]
    exact (Real.sqrt_sq hcw'_nn).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg cu']))
  exact ⟨hρpos, hρsq, hcsq, hαβ, hα1, hβ1, hcu'_pos, hcu'_le, hcw'_nn, hcw'_le, hnorm_sq,
    hratio_inc, hratio_le1⟩

/-! ### 3. Algebraic Stage State Machine -/

/-- State of the iterative dyadic stage machine tracking active scale `q`, tree coordinates
`coeff`, fresh-index watermark `nextFresh`, active pivot `v`, and sibling block start `base`. -/
structure StageState where
  /-- Current dyadic scale exponent. -/
  q : ℕ
  /-- Tree-indexed coordinates of the current stage vector. -/
  coeff : ℕ → ℝ
  /-- Upper bound on the support of `coeff`. -/
  nextFresh : ℕ
  /-- Active pivot coordinate satisfying `tau M₀ q / 2 < coeff v`. -/
  v : ℕ
  /-- Start index of the 4-coordinate sibling block paired with `v`. -/
  base : ℕ

private def initState (M₀ : ℕ) : StageState where
  q := 0
  coeff := fun x ↦ if x < M₀ then 1 / Real.sqrt M₀ else 0
  nextFresh := M₀ + 4
  v := 0
  base := M₀

/-- Invariant satisfied by every state along `stageSeq`. -/
structure ValidState (M₀ : ℕ) (st : StageState) : Prop where
  /-- All coordinates are nonnegative. -/
  coeff_nonneg : ∀ x, 0 ≤ st.coeff x
  /-- All coordinates are bounded above by `tau M₀ st.q`. -/
  coeff_le : ∀ x, st.coeff x ≤ tau M₀ st.q
  /-- Coordinates from `nextFresh` onward vanish. -/
  coeff_zero : ∀ x, st.nextFresh ≤ x → st.coeff x = 0
  /-- The pivot lies strictly before the sibling block. -/
  v_lt_base : st.v < st.base
  /-- The sibling block occupies the last 4 indices before `nextFresh`. -/
  base_add_four : st.base + 4 = st.nextFresh
  /-- The pivot coordinate exceeds half the current scale threshold. -/
  coeff_v_gt : tau M₀ st.q / 2 < st.coeff st.v
  /-- All four coordinates in the sibling block are equal. -/
  coeff_base_eq : ∀ r < 4, st.coeff (st.base + r) = st.coeff st.base
  /-- Combined energy of pivot and sibling block is bounded by `tau M₀ st.q ^ 2`. -/
  pair_sq_le : st.coeff st.v ^ 2 + (2 * st.coeff st.base) ^ 2 ≤ tau M₀ st.q ^ 2
  /-- Total squared norm stays at least `1 / 2`. -/
  energy_ge : (1 / 2 : ℝ) ≤ ∑ x ∈ Finset.range st.nextFresh, st.coeff x ^ 2
  /-- Total squared norm stays at most `1`. -/
  energy_le : ∑ x ∈ Finset.range st.nextFresh, st.coeff x ^ 2 ≤ 1

/-- Predicate indicating a small positive step `0 < b n < tau M₀ st.q / 8` handled by a 2D
rotation on the pivot-block plane. -/
def isRotStep (b : ℕ → ℝ) (M₀ n : ℕ) (st : StageState) : Prop :=
  0 < b n ∧ b n < tau M₀ st.q / 8

@[simp]
lemma isRotStep_iff (b : ℕ → ℝ) (M₀ n : ℕ) (st : StageState) :
    isRotStep b M₀ n st ↔ 0 < b n ∧ b n < tau M₀ st.q / 8 := Iff.rfl

/-- Predicate indicating a large step `tau M₀ st.q / 8 ≤ b n` handled by a jump coordinate. -/
def isJumpStep (b : ℕ → ℝ) (M₀ n : ℕ) (st : StageState) : Prop :=
  tau M₀ st.q / 8 ≤ b n

@[simp]
lemma isJumpStep_iff (b : ℕ → ℝ) (M₀ n : ℕ) (st : StageState) :
    isJumpStep b M₀ n st ↔ tau M₀ st.q / 8 ≤ b n := Iff.rfl

private def rawStepState (b : ℕ → ℝ) (M₀ n : ℕ) (st : StageState) : StageState :=
  @ite _ (isRotStep b M₀ n st) (Classical.propDecidable _) (
    let cu := st.coeff st.v; let cw := 2 * st.coeff st.base
    let ρ := Real.sqrt (cu ^ 2 + cw ^ 2); let s := b n / ρ; let c := Real.sqrt (1 - s ^ 2)
    { st with coeff := fun x ↦
        if x = st.v then c * (c * cu - s * cw)
        else if st.base ≤ x ∧ x < st.base + 4 then c * (c * cw + s * cu) / 2 else st.coeff x })
    st

private def normalizeState (M₀ : ℕ) (st : StageState) : StageState :=
  @ite _ (tau M₀ st.q / 2 < st.coeff st.v) (Classical.propDecidable _) st
    (@dite _ (∃ q', st.q ≤ q' ∧ ∃ v' < st.nextFresh, tau M₀ q' / 2 < st.coeff v')
      (Classical.propDecidable _)
      (fun h ↦ StageState.mk (@Nat.find _ (Classical.decPred _) h) st.coeff (st.nextFresh + 4)
        (@Nat.find _ (Classical.decPred _) (@Nat.find_spec _ (Classical.decPred _) h).2)
        st.nextFresh)
      (fun _ ↦ st))

/-- Sequence of stage states produced by applying `rawStepState` and `normalizeState` starting
from `initState M₀`. -/
def stageSeq (b : ℕ → ℝ) (M₀ N : ℕ) : ℕ → StageState
  | 0 => initState M₀
  | k + 1 => normalizeState M₀ (rawStepState b M₀ (N + k) (stageSeq b M₀ N k))

private lemma rawStep_coeff_other {b : ℕ → ℝ} {M₀ n : ℕ} {st : StageState} {x : ℕ}
    (hxv : x ≠ st.v) (hxb : ¬ (st.base ≤ x ∧ x < st.base + 4)) :
    (rawStepState b M₀ n st).coeff x = st.coeff x := by
  classical
  dsimp [rawStepState]; split_ifs <;> simp [hxv, hxb]

private lemma initState_energy {M₀ : ℕ} (hM₀ : 16 ≤ M₀) :
    ∑ x ∈ Finset.range (initState M₀).nextFresh, (initState M₀).coeff x ^ 2 = 1 := by
  have hMpos : (0 : ℝ) < M₀ := by exact_mod_cast (by omega : 0 < M₀)
  dsimp [initState]; rw [Finset.sum_range_add]
  have h1 : ∑ x ∈ Finset.range M₀, (if x < M₀ then 1 / Real.sqrt M₀ else 0) ^ 2 = 1 := by
    rw [Finset.sum_congr rfl fun x hx ↦ show _ = (M₀ : ℝ)⁻¹ by
        simp [Finset.mem_range.mp hx, Real.sq_sqrt hMpos.le],
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hMpos.ne']
  have h2 : ∑ x ∈ Finset.range 4, (if M₀ + x < M₀ then 1 / Real.sqrt M₀ else 0) ^ 2 = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by simp [show ¬ M₀ + x < M₀ by omega]
  linarith

private lemma initState_valid {M₀ : ℕ} (hM₀ : 16 ≤ M₀) : ValidState M₀ (initState M₀) := by
  have hMpos : (0 : ℝ) < M₀ := by exact_mod_cast (by omega : 0 < M₀)
  have htau0 : tau M₀ 0 = 1 / Real.sqrt M₀ := by simp [tau]
  have hsum := initState_energy hM₀
  refine ⟨fun x ↦ by dsimp [initState]; split_ifs <;> positivity, fun x ↦ ?_,
    fun x hx ↦ by dsimp [initState] at hx ⊢; simp [show ¬ x < M₀ by omega],
    by dsimp [initState]; omega, rfl,
    by dsimp [initState]; rw [htau0]; simp [show 0 < M₀ by omega],
    fun r _ ↦ by dsimp [initState]; simp [show ¬ M₀ + r < M₀ by omega],
    by dsimp [initState]; rw [htau0]; simp [show 0 < M₀ by omega], by linarith, by linarith⟩
  dsimp [initState]; rw [htau0]; split_ifs
  · exact le_rfl
  · positivity

private lemma sum_sq_update_five {f : ℕ → ℝ} {nextFresh v base : ℕ}
    (hv : v < base) (hb : base + 4 = nextFresh) (cu' cw' : ℝ)
    (heq : ∀ r < 4, f (base + r) = f base) :
    ∑ x ∈ Finset.range nextFresh,
        (if x = v then cu' else if base ≤ x ∧ x < base + 4 then cw' / 2 else f x) ^ 2 =
      (∑ x ∈ Finset.range nextFresh, f x ^ 2) +
        (cu' ^ 2 + cw' ^ 2 - (f v ^ 2 + (2 * f base) ^ 2)) := by
  let f' : ℕ → ℝ := fun x ↦
    if x = v then cu' else if base ≤ x ∧ x < base + 4 then cw' / 2 else f x
  change ∑ x ∈ Finset.range nextFresh, f' x ^ 2 = _
  have hdiff : ∑ x ∈ Finset.range nextFresh, (f' x ^ 2 - f x ^ 2) =
      cu' ^ 2 + cw' ^ 2 - (f v ^ 2 + (2 * f base) ^ 2) := by
    let S : Finset ℕ := {v, base, base + 1, base + 2, base + 3}
    have hsub : S ⊆ Finset.range nextFresh := fun x hx ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx; rw [Finset.mem_range]; omega
    rw [← Finset.sum_subset hsub]
    · simp only [S, Finset.sum_insert (show v ∉ ({base, base + 1, base + 2, base + 3} : Finset ℕ)
          by simp; omega),
        Finset.sum_insert (show base ∉ ({base + 1, base + 2, base + 3} : Finset ℕ) by simp),
        Finset.sum_insert (show base + 1 ∉ ({base + 2, base + 3} : Finset ℕ) by simp),
        Finset.sum_insert (show base + 2 ∉ ({base + 3} : Finset ℕ) by simp), Finset.sum_singleton]
      have hfb : ∀ r < 4, f' (base + r) = cw' / 2 := fun r hr ↦ by
        dsimp [f']; simp [show base + r ≠ v by omega, hr]
      rw [show f' v = cu' by simp [f'], show f' base = cw' / 2 by simpa using hfb 0 (by omega),
        hfb 1 (by omega), hfb 2 (by omega), hfb 3 (by omega),
        heq 1 (by omega), heq 2 (by omega), heq 3 (by omega)]; ring
    · intro x _ hxS
      have hne : x ≠ v ∧ ¬ (base ≤ x ∧ x < base + 4) := by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hxS; omega
      dsimp [f']; simp [hne.1, hne.2]
  rw [Finset.sum_sub_distrib] at hdiff; linarith

private lemma exists_stage_coord_gt {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (q : ℕ) {f : ℕ → ℝ} {nf : ℕ}
    (hf0 : ∀ x, 0 ≤ f x) (hsum : (1 / 2 : ℝ) ≤ ∑ x ∈ Finset.range nf, f x ^ 2) :
    ∃ q', q ≤ q' ∧ ∃ v' < nf, tau M₀ q' / 2 < f v' := by
  have hex : ∃ v' < nf, 0 < f v' := by
    by_contra hall; push Not at hall
    have h0 : ∑ x ∈ Finset.range nf, f x ^ 2 = 0 := Finset.sum_eq_zero fun x hx ↦ by
      rw [le_antisymm (hall x (Finset.mem_range.mp hx)) (hf0 x)]; norm_num
    linarith
  obtain ⟨v', hv', hfv'⟩ := hex
  have htend : Tendsto (fun m : ℕ ↦ tau M₀ (q + m) / 2) atTop (𝓝 0) := by
    have hmul := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).const_mul (tau M₀ q / 2)
    rw [mul_zero] at hmul
    exact hmul.congr fun m ↦ by dsimp [tau]; rw [pow_add, one_div_pow]; ring
  obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.mp htend) (f v') hfv'
  have hlt := hm m le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity [tau_pos hM₀ (q + m)])] at hlt
  exact ⟨q + m, Nat.le_add_right q m, v', hv', hlt⟩

private lemma rawStep_energy_and_bounds {b : ℕ → ℝ} {M₀ n : ℕ} (hM₀ : 16 ≤ M₀) {st : StageState}
    (hst : ValidState M₀ st) (hrot : isRotStep b M₀ n st) :
    let st' := rawStepState b M₀ n st
    st'.q = st.q ∧ st'.nextFresh = st.nextFresh ∧ st'.v = st.v ∧ st'.base = st.base ∧
    (∀ x, 0 ≤ st'.coeff x ∧ st'.coeff x ≤ tau M₀ st.q) ∧
    (∀ x, st.nextFresh ≤ x → st'.coeff x = 0) ∧
    (∀ r < 4, st'.coeff (st.base + r) = st'.coeff st.base) ∧ st'.coeff st.base ≤ tau M₀ st.q / 2 ∧
    st'.coeff st.v ^ 2 + (2 * st'.coeff st.base) ^ 2 =
      st.coeff st.v ^ 2 + (2 * st.coeff st.base) ^ 2 - b n ^ 2 ∧
    (∑ x ∈ Finset.range st.nextFresh, st'.coeff x ^ 2) =
      (∑ x ∈ Finset.range st.nextFresh, st.coeff x ^ 2) - b n ^ 2 ∧
    (2 * st.coeff st.base) / Real.sqrt (st.coeff st.v ^ 2 + (2 * st.coeff st.base) ^ 2) +
        b n / (4 * tau M₀ st.q) ≤
      (2 * st'.coeff st.base) / Real.sqrt (st'.coeff st.v ^ 2 + (2 * st'.coeff st.base) ^ 2) ∧
    (2 * st'.coeff st.base) / Real.sqrt (st'.coeff st.v ^ 2 + (2 * st'.coeff st.base) ^ 2) ≤ 1 := by
  classical
  set cu := st.coeff st.v; set cw := 2 * st.coeff st.base
  set ρ := Real.sqrt (cu ^ 2 + cw ^ 2); set s := b n / ρ; set c := Real.sqrt (1 - s ^ 2)
  set cu' := c * (c * cu - s * cw); set cw' := c * (c * cw + s * cu)
  rcases rot2d_props (tau_pos hM₀ st.q) hst.coeff_v_gt (by linarith [hst.coeff_nonneg st.base])
      hst.pair_sq_le hrot.1 hrot.2 with
    ⟨_, _, _, _, _, _, hcu'_pos, hcu'_le, hcw'_nn, hcw'_le, hnorm_sq, hinc, hle1⟩
  have hraw : rawStepState b M₀ n st = { st with coeff := fun x ↦
      if x = st.v then cu'
      else if st.base ≤ x ∧ x < st.base + 4 then cw' / 2 else st.coeff x } := by
    dsimp [rawStepState, cu', cw', c, s, ρ, cu, cw]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hrot h]
  set st' := rawStepState b M₀ n st; have hv_lt := hst.v_lt_base; have hbase4 := hst.base_add_four
  have hcu'_eq : st'.coeff st.v = cu' := by rw [hraw]; simp
  have hcw'_eq : 2 * st'.coeff st.base = cw' := by
    rw [hraw]; dsimp; simp [show st.base ≠ st.v by omega]; ring
  have h4eq : ∀ r < 4, st'.coeff (st.base + r) = st'.coeff st.base := fun r hr ↦ by
    rw [hraw]; dsimp; simp [show st.base + r ≠ st.v by omega, show st.base ≠ st.v by omega, hr]
  have hcb : ∀ x, 0 ≤ st'.coeff x ∧ st'.coeff x ≤ tau M₀ st.q := fun x ↦ by
    by_cases hxv : x = st.v
    · subst hxv; rw [hcu'_eq]; exact ⟨hcu'_pos.le, hcu'_le⟩
    · by_cases hxb : st.base ≤ x ∧ x < st.base + 4
      · have heq : st'.coeff x = st'.coeff st.base := by
          have := h4eq (x - st.base) (by omega); rwa [Nat.add_sub_cancel' hxb.1] at this
        rw [heq]; constructor <;> linarith [hcw'_eq]
      · rw [rawStep_coeff_other hxv hxb]; exact ⟨hst.coeff_nonneg x, hst.coeff_le x⟩
  have hzero : ∀ x, st.nextFresh ≤ x → st'.coeff x = 0 := fun x hx ↦ by
    rw [rawStep_coeff_other (by omega) (by omega)]; exact hst.coeff_zero x hx
  have hsum : (∑ x ∈ Finset.range st.nextFresh, st'.coeff x ^ 2) =
      (∑ x ∈ Finset.range st.nextFresh, st.coeff x ^ 2) - b n ^ 2 := by
    have h5 := sum_sq_update_five hv_lt hbase4 cu' cw' hst.coeff_base_eq
    have hcongr : (∑ x ∈ Finset.range st.nextFresh, st'.coeff x ^ 2) =
        ∑ x ∈ Finset.range st.nextFresh,
          (if x = st.v then cu' else if st.base ≤ x ∧ x < st.base + 4 then cw' / 2
           else st.coeff x) ^ 2 := by rw [hraw]
    rw [hcongr, h5]; change _ + _ = _ - _; linarith
  refine ⟨by rw [hraw], by rw [hraw], by rw [hraw], by rw [hraw], hcb, hzero, h4eq,
    by linarith [hcw'_eq], by rw [hcu'_eq, hcw'_eq]; exact hnorm_sq, hsum,
    by rw [hcu'_eq, hcw'_eq]; exact hinc, by rw [hcu'_eq, hcw'_eq]; exact hle1⟩

private lemma normalizeState_eq_of_not_stay {M₀ : ℕ} {st : StageState}
    (hstay : ¬ tau M₀ st.q / 2 < st.coeff st.v)
    (hex : ∃ q', st.q ≤ q' ∧ ∃ v' < st.nextFresh, tau M₀ q' / 2 < st.coeff v') :
    ∃ q' v', st.q ≤ q' ∧ v' < st.nextFresh ∧ tau M₀ q' / 2 < st.coeff v' ∧
      (∀ q'' < q', st.q ≤ q'' → ∀ v'' < st.nextFresh, st.coeff v'' ≤ tau M₀ q'' / 2) ∧
      normalizeState M₀ st = StageState.mk q' st.coeff (st.nextFresh + 4) v' st.nextFresh := by
  classical
  dsimp only [normalizeState]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hstay]
  split_ifs with h2
  · refine ⟨@Nat.find _ (Classical.decPred _) h2,
      @Nat.find _ (Classical.decPred _) (@Nat.find_spec _ (Classical.decPred _) h2).2,
      (@Nat.find_spec _ (Classical.decPred _) h2).1,
      (@Nat.find_spec _ (Classical.decPred _) (@Nat.find_spec _ (Classical.decPred _) h2).2).1,
      (@Nat.find_spec _ (Classical.decPred _) (@Nat.find_spec _ (Classical.decPred _) h2).2).2,
      fun q'' hlt hge v'' hv'' ↦ ?_, rfl⟩
    have hmin := @Nat.find_min _ (Classical.decPred _) h2 q'' hlt
    push Not at hmin; exact hmin hge v'' hv''
  · exact absurd hex h2

private lemma tail_sum_le {b : ℕ → ℝ} {N : ℕ}
    (htail : ∑' j : ℕ, b (N + j) ^ 2 ≤ 1 / 100000) (hb2 : Summable (fun n ↦ b n ^ 2)) (k : ℕ) :
    ∑ j ∈ Finset.range k, b (N + j) ^ 2 ≤ 1 / 100000 :=
  ((((summable_nat_add_iff N).mpr hb2).congr fun j ↦ by rw [Nat.add_comm]).sum_le_tsum _
    fun _ _ ↦ sq_nonneg _).trans htail

lemma stageSeq_valid_and_energy {b : ℕ → ℝ} {M₀ N : ℕ} (hM₀ : 16 ≤ M₀)
    (htail : ∑' j : ℕ, b (N + j) ^ 2 ≤ 1 / 100000) (hb2 : Summable (fun n ↦ b n ^ 2)) (k : ℕ) :
    let st := stageSeq b M₀ N k
    ValidState M₀ st ∧
      1 - (∑ j ∈ Finset.range k, b (N + j) ^ 2) ≤
        ∑ x ∈ Finset.range st.nextFresh, st.coeff x ^ 2 := by
  classical
  induction k with
  | zero => exact ⟨initState_valid hM₀, by simp [stageSeq, initState_energy hM₀]⟩
  | succ k ih =>
    rcases ih with ⟨hst, hen⟩
    set st := stageSeq b M₀ N k; set st₁ := rawStepState b M₀ (N + k) st
    have htail_k := tail_sum_le htail hb2 (k + 1)
    by_cases hrot : isRotStep b M₀ (N + k) st
    · obtain ⟨hq1, hnf1, hv1, hbase1, hcb1, hzero1, h4eq1, _, hnorm1, hsum1, _, _⟩ :=
        rawStep_energy_and_bounds hM₀ hst hrot
      have hnf1' : st₁.nextFresh = st.nextFresh := hnf1
      have hzero1' : ∀ x, st₁.nextFresh ≤ x → st₁.coeff x = 0 := fun x hx ↦
        hzero1 x (by rw [← hnf1']; exact hx)
      have hen1 : 1 - ∑ j ∈ Finset.range (k + 1), b (N + j) ^ 2 ≤
          ∑ x ∈ Finset.range st₁.nextFresh, st₁.coeff x ^ 2 := by
        rw [hnf1', hsum1, Finset.sum_range_succ]; linarith
      have hge_half : (1 / 2 : ℝ) ≤ ∑ x ∈ Finset.range st₁.nextFresh, st₁.coeff x ^ 2 := by
        linarith
      have hle_one : ∑ x ∈ Finset.range st₁.nextFresh, st₁.coeff x ^ 2 ≤ 1 := by
        rw [hnf1', hsum1]; linarith [hst.energy_le, sq_nonneg (b (N + k))]
      change ValidState M₀ (normalizeState M₀ st₁) ∧
        1 - ∑ j ∈ Finset.range (k + 1), b (N + j) ^ 2 ≤
          ∑ x ∈ Finset.range (normalizeState M₀ st₁).nextFresh, (normalizeState M₀ st₁).coeff x ^ 2
      by_cases hstay : tau M₀ st₁.q / 2 < st₁.coeff st₁.v
      · rw [show normalizeState M₀ st₁ = st₁ by
            dsimp [normalizeState]; exact ite_eq_left_iff.mpr fun h ↦ absurd hstay h]
        refine ⟨⟨fun x ↦ (hcb1 x).1, fun x ↦ by rw [hq1]; exact (hcb1 x).2, hzero1',
          by rw [hv1, hbase1]; exact hst.v_lt_base, by rw [hbase1, hnf1']; exact hst.base_add_four,
          hstay, fun r hr ↦ by rw [hbase1]; exact h4eq1 r hr, ?_, hge_half, hle_one⟩, hen1⟩
        rw [hv1, hbase1, hq1, hnorm1]; linarith [hst.pair_sq_le, sq_nonneg (b (N + k))]
      · obtain ⟨q', v', hq'ge, hv'lt, hv'gt, hq'min, hnorm_eq⟩ :=
          normalizeState_eq_of_not_stay hstay
            (exists_stage_coord_gt hM₀ st₁.q (fun x ↦ (hcb1 x).1) hge_half)
        rw [hnorm_eq]
        have hsum_add4 : ∑ x ∈ Finset.range (st₁.nextFresh + 4), st₁.coeff x ^ 2 =
            ∑ x ∈ Finset.range st₁.nextFresh, st₁.coeff x ^ 2 := by
          rw [Finset.sum_range_add]
          have h0 : ∑ r ∈ Finset.range 4, st₁.coeff (st₁.nextFresh + r) ^ 2 = 0 :=
            Finset.sum_eq_zero fun r _ ↦ by rw [hzero1' _ (by omega)]; norm_num
          linarith
        have hle_q' : ∀ x, st₁.coeff x ≤ tau M₀ q' := fun x ↦ by
          by_cases hqeq : q' = st₁.q
          · rw [hqeq, hq1]; exact (hcb1 x).2
          · have hqlt : st₁.q < q' := lt_of_le_of_ne hq'ge (Ne.symm hqeq)
            by_cases hx : x < st₁.nextFresh
            · have hle := hq'min (q' - 1) (by omega) (by omega) x hx
              rwa [show tau M₀ (q' - 1) / 2 = tau M₀ q' by
                rw [← tau_succ, Nat.sub_add_cancel (by omega)]] at hle
            · rw [hzero1' x (by omega)]; exact (tau_pos hM₀ q').le
        refine ⟨⟨fun x ↦ (hcb1 x).1, hle_q', fun x hx ↦ hzero1' x (by dsimp at hx; omega), hv'lt,
          rfl, hv'gt, fun r _ ↦ by rw [hzero1' (st₁.nextFresh + r) (by omega), hzero1' _ le_rfl],
          ?_, by rw [hsum_add4]; exact hge_half, by rw [hsum_add4]; exact hle_one⟩,
          by rw [hsum_add4]; exact hen1⟩
        rw [hzero1' st₁.nextFresh le_rfl, mul_zero, zero_pow (by norm_num), add_zero]
        exact sq_le_sq' (by linarith [(hcb1 v').1, tau_pos hM₀ q']) (hle_q' v')
    · have hst2 : normalizeState M₀ st₁ = st := by
        rw [show st₁ = st by
            dsimp [st₁, rawStepState]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hrot]
        dsimp [normalizeState]; exact ite_eq_left_iff.mpr fun h ↦ absurd hst.coeff_v_gt h
      dsimp only [stageSeq]; rw [hst2]
      exact ⟨hst, by rw [Finset.sum_range_succ]; linarith [sq_nonneg (b (N + k))]⟩

lemma stageSeq_mono_q_base {b : ℕ → ℝ} {M₀ N : ℕ} (hM₀ : 16 ≤ M₀)
    (htail : ∑' j : ℕ, b (N + j) ^ 2 ≤ 1 / 100000) (hb2 : Summable (fun n ↦ b n ^ 2)) :
    Monotone (fun k ↦ (stageSeq b M₀ N k).q) ∧ Monotone (fun k ↦ (stageSeq b M₀ N k).base) ∧
    (∀ k, (stageSeq b M₀ N k).q < (stageSeq b M₀ N (k + 1)).q →
      (stageSeq b M₀ N k).base + 4 = (stageSeq b M₀ N (k + 1)).base) := by
  have hstep : ∀ k, (stageSeq b M₀ N k).q ≤ (stageSeq b M₀ N (k + 1)).q ∧
      (stageSeq b M₀ N k).base ≤ (stageSeq b M₀ N (k + 1)).base ∧
      ((stageSeq b M₀ N k).q < (stageSeq b M₀ N (k + 1)).q →
        (stageSeq b M₀ N k).base + 4 = (stageSeq b M₀ N (k + 1)).base) := fun k ↦ by
    have hst := (stageSeq_valid_and_energy hM₀ htail hb2 k).1
    set st := stageSeq b M₀ N k; set st₁ := rawStepState b M₀ (N + k) st
    have hq1 : st₁.q = st.q := by dsimp [st₁, rawStepState]; split_ifs <;> rfl
    have hbase1 : st₁.base = st.base := by dsimp [st₁, rawStepState]; split_ifs <;> rfl
    have hnf1 : st₁.nextFresh = st.nextFresh := by dsimp [st₁, rawStepState]; split_ifs <;> rfl
    have hbase4 := hst.base_add_four
    change st.q ≤ (normalizeState M₀ st₁).q ∧ st.base ≤ (normalizeState M₀ st₁).base ∧
      (st.q < (normalizeState M₀ st₁).q → st.base + 4 = (normalizeState M₀ st₁).base)
    dsimp only [normalizeState]; split_ifs with hstay hex
    · exact ⟨hq1.ge, hbase1.ge, fun h ↦ by omega⟩
    · have hge : st₁.q ≤ @Nat.find _ (Classical.decPred _) hex :=
        (@Nat.find_spec _ (Classical.decPred _) hex).1
      exact ⟨by dsimp; omega, by dsimp; omega, fun _ ↦ by dsimp; omega⟩
    · exact ⟨hq1.ge, hbase1.ge, fun h ↦ by omega⟩
  exact ⟨monotone_nat_of_le_succ fun k ↦ (hstep k).1,
    monotone_nat_of_le_succ fun k ↦ (hstep k).2.1, fun k ↦ (hstep k).2.2⟩

/-! ### 4. Potential Function for Partial-Sum Bounds -/

private def activeCard (M₀ : ℕ) (st : StageState) : ℕ :=
  (@Finset.filter _ (fun x ↦ tau M₀ st.q / 2 < st.coeff x)
    (Classical.decPred _) (Finset.range st.nextFresh)).card

private def rotRatio (st : StageState) : ℝ :=
  (2 * st.coeff st.base) / Real.sqrt (st.coeff st.v ^ 2 + (2 * st.coeff st.base) ^ 2)

private def statePot (M₀ : ℕ) (st : StageState) : ℝ :=
  32 / tau M₀ st.q - 4 * tau M₀ st.q * ((activeCard M₀ st : ℝ) - rotRatio st)

private def totalPot (b : ℕ → ℝ) (M₀ N k : ℕ) : ℝ :=
  statePot M₀ (stageSeq b M₀ N k) +
    (8 / tau M₀ (stageSeq b M₀ N k).q) * ∑ j ∈ Finset.range k, b (N + j) ^ 2

private lemma statePot_bounds {M₀ : ℕ} (hM₀ : 16 ≤ M₀) {st : StageState}
    (hst : ValidState M₀ st) :
    16 / tau M₀ st.q < statePot M₀ st ∧ statePot M₀ st ≤ 32 / tau M₀ st.q := by
  classical
  have hτpos : 0 < tau M₀ st.q := tau_pos hM₀ st.q
  have hv_lt : st.v < st.nextFresh := by have := hst.v_lt_base; have := hst.base_add_four; omega
  have hv_mem :
      st.v ∈ (Finset.range st.nextFresh).filter (fun x ↦ tau M₀ st.q / 2 < st.coeff x) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv_lt, hst.coeff_v_gt⟩
  have hcard_lt : (activeCard M₀ st : ℝ) * (tau M₀ st.q / 2) ^ 2 < 1 := by
    have hlt_sum :
        ∑ _x ∈ (Finset.range st.nextFresh).filter (fun x ↦ tau M₀ st.q / 2 < st.coeff x),
          (tau M₀ st.q / 2) ^ 2 <
        ∑ x ∈ (Finset.range st.nextFresh).filter (fun x ↦ tau M₀ st.q / 2 < st.coeff x),
          st.coeff x ^ 2 := Finset.sum_lt_sum_of_nonempty ⟨st.v, hv_mem⟩ fun x hx ↦ by
      have hgt := (Finset.mem_filter.mp hx).2; nlinarith [hst.coeff_nonneg x]
    have hle_sum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x ↦ st.coeff x ^ 2)
      (Finset.filter_subset (fun x ↦ tau M₀ st.q / 2 < st.coeff x) (Finset.range st.nextFresh))
      fun _ _ _ ↦ sq_nonneg _
    rw [Finset.sum_const, nsmul_eq_mul] at hlt_sum
    exact hlt_sum.trans_le (hle_sum.trans hst.energy_le)
  have h4τk : 4 * tau M₀ st.q * (activeCard M₀ st : ℝ) < 16 / tau M₀ st.q := by
    rw [lt_div_iff₀ hτpos]; nlinarith
  have hr_nn : 0 ≤ rotRatio st :=
    div_nonneg (by linarith [hst.coeff_nonneg st.base]) (Real.sqrt_nonneg _)
  have hr_le1 : rotRatio st ≤ 1 := by
    dsimp [rotRatio]; rw [div_le_one (Real.sqrt_pos.mpr (by nlinarith [hst.coeff_v_gt]))]
    exact (Real.sqrt_sq (by linarith [hst.coeff_nonneg st.base])).symm.trans_le
      (Real.sqrt_le_sqrt (by linarith [sq_nonneg (st.coeff st.v)]))
  have hk1 : (1 : ℝ) ≤ activeCard M₀ st := by exact_mod_cast Finset.card_pos.mpr ⟨st.v, hv_mem⟩
  have hsub16 : 32 / tau M₀ st.q - 16 / tau M₀ st.q = 16 / tau M₀ st.q := by ring
  dsimp [statePot]; constructor <;> nlinarith

private lemma totalPot_step_ge {b : ℕ → ℝ} {M₀ N : ℕ} (hM₀ : 16 ≤ M₀) (hb0 : ∀ n, 0 ≤ b n)
    (htail : ∑' j : ℕ, b (N + j) ^ 2 ≤ 1 / 100000) (hb2 : Summable (fun n ↦ b n ^ 2)) (k : ℕ) :
    totalPot b M₀ N k + b (N + k) ≤ totalPot b M₀ N (k + 1) := by
  classical
  have hst := (stageSeq_valid_and_energy hM₀ htail hb2 k).1
  have hst_next := (stageSeq_valid_and_energy hM₀ htail hb2 (k + 1)).1
  set st := stageSeq b M₀ N k; set st' := stageSeq b M₀ N (k + 1)
  have hτpos : 0 < tau M₀ st.q := tau_pos hM₀ st.q
  by_cases hrot : isRotStep b M₀ (N + k) st
  · set st₁ := rawStepState b M₀ (N + k) st
    obtain ⟨hq1, hnf1, hv1, hbase1, hcb1, hzero1, h4eq1, hcw'2, _, hsum1, hinc, hr1⟩ :=
      rawStep_energy_and_bounds hM₀ hst hrot
    have htail_inc : (8 / tau M₀ st.q) * ∑ j ∈ Finset.range k, b (N + j) ^ 2 ≤
        (8 / tau M₀ st'.q) * ∑ j ∈ Finset.range (k + 1), b (N + j) ^ 2 :=
      mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (tau_pos hM₀ st'.q)
        (tau_antitone hM₀ ((stageSeq_mono_q_base hM₀ htail hb2).1 (Nat.le_succ k))))
        (by rw [Finset.sum_range_succ]; linarith [sq_nonneg (b (N + k))])
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (div_nonneg (by norm_num) (tau_pos hM₀ st'.q).le)
    have hpot_inc : statePot M₀ st + b (N + k) ≤ statePot M₀ st' := by
      have hst'_def : st' = normalizeState M₀ st₁ := rfl
      have hcancel : 4 * tau M₀ st.q * (b (N + k) / (4 * tau M₀ st.q)) = b (N + k) := by
        field_simp [hτpos.ne']
      by_cases hstay : tau M₀ st₁.q / 2 < st₁.coeff st₁.v
      · have hst'_eq : st' = st₁ := by
          rw [hst'_def]; dsimp [normalizeState]; exact ite_eq_left_iff.mpr fun h ↦ absurd hstay h
        have hcard_eq : activeCard M₀ st' = activeCard M₀ st := by
          dsimp [activeCard]; rw [hst'_eq, hnf1, hq1]; congr 1; ext x
          simp only [Finset.mem_filter, Finset.mem_range]; refine and_congr_right fun _ ↦ ?_
          by_cases hxv : x = st.v
          · subst hxv; exact iff_of_true (by rwa [← hq1, ← hv1]) hst.coeff_v_gt
          · by_cases hxb : st.base ≤ x ∧ x < st.base + 4
            · have h1 : st₁.coeff x = st₁.coeff st.base := by
                have := h4eq1 (x - st.base) (by omega); rwa [Nat.add_sub_cancel' hxb.1] at this
              have h2 : st.coeff x = st.coeff st.base := by
                have := hst.coeff_base_eq (x - st.base) (by omega)
                rwa [Nat.add_sub_cancel' hxb.1] at this
              have hb_le : st.coeff st.base ≤ tau M₀ st.q / 2 := by
                nlinarith [hst.pair_sq_le, hst.coeff_nonneg st.base, sq_nonneg (st.coeff st.v)]
              rw [h1, h2]; exact iff_of_false (by linarith) (by linarith)
            · rw [rawStep_coeff_other hxv hxb]
        have hr_eq : rotRatio st' = (2 * st₁.coeff st.base) /
            Real.sqrt (st₁.coeff st.v ^ 2 + (2 * st₁.coeff st.base) ^ 2) := by
          rw [hst'_eq]; dsimp [rotRatio]; rw [hv1, hbase1]
        dsimp [statePot]; rw [hcard_eq, hr_eq, hst'_eq, hq1]
        have hmul := mul_le_mul_of_nonneg_left (show rotRatio st + b (N + k) / (4 * tau M₀ st.q) ≤ _
          from hinc) (show (0 : ℝ) ≤ 4 * tau M₀ st.q by positivity)
        linarith
      · have hge_half : (1 / 2 : ℝ) ≤ ∑ x ∈ Finset.range st₁.nextFresh, st₁.coeff x ^ 2 := by
          have hen := (stageSeq_valid_and_energy hM₀ htail hb2 k).2
          have htk := tail_sum_le htail hb2 (k + 1)
          rw [hnf1, hsum1]; rw [Finset.sum_range_succ] at htk; linarith
        obtain ⟨q', v', _, _, _, _, hnorm_eq⟩ := normalizeState_eq_of_not_stay hstay
          (exists_stage_coord_gt hM₀ st₁.q (fun x ↦ (hcb1 x).1) hge_half)
        have hst'_eq : st' = StageState.mk q' st₁.coeff (st₁.nextFresh + 4) v' st₁.nextFresh := by
          rw [hst'_def, hnorm_eq]
        have hr_next0 : rotRatio st' = 0 := by
          rw [hst'_eq]; dsimp [rotRatio]
          rw [hzero1 st₁.nextFresh (by rw [← hnf1]), mul_zero, zero_div]
        have hmul := mul_le_mul_of_nonneg_left
          (show b (N + k) / (4 * tau M₀ st.q) ≤ 1 - rotRatio st by dsimp [rotRatio]; linarith)
          (show (0 : ℝ) ≤ 4 * tau M₀ st.q by positivity)
        have hv_lt : st.v < st.nextFresh := by
          have := hst.v_lt_base; have := hst.base_add_four; omega
        by_cases hqsame : st'.q = st.q
        · have hcard_sub : activeCard M₀ st' + 1 = activeCard M₀ st := by
            set S₁ := (Finset.range st.nextFresh).filter (fun x ↦ tau M₀ st.q / 2 < st.coeff x)
            set S₂ := (Finset.range st'.nextFresh).filter (fun x ↦ tau M₀ st'.q / 2 < st'.coeff x)
            have hv_in : st.v ∈ S₁ :=
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv_lt, hst.coeff_v_gt⟩
            have hS2_eq : S₂ = S₁.erase st.v := by
              ext x; simp only [S₁, S₂, Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
              rw [hqsame, hst'_eq]; dsimp only
              constructor
              · rintro ⟨_, hgt⟩
                have hxv : x ≠ st.v := fun heq ↦ by
                  subst heq; rw [hq1, hv1] at hstay; exact hstay hgt
                have hx_lt1 : x < st.nextFresh := by
                  by_contra hge; linarith [hzero1 x (not_lt.mp hge)]
                refine ⟨hxv, hx_lt1, ?_⟩
                by_cases hxb : st.base ≤ x ∧ x < st.base + 4
                · have h1 : st₁.coeff x = st₁.coeff st.base := by
                    have := h4eq1 (x - st.base) (by omega); rwa [Nat.add_sub_cancel' hxb.1] at this
                  linarith
                · rwa [← rawStep_coeff_other hxv hxb]
              · rintro ⟨hxv, hx_lt, hgt⟩; refine ⟨by rw [hnf1]; omega, ?_⟩
                by_cases hxb : st.base ≤ x ∧ x < st.base + 4
                · have h2 : st.coeff x = st.coeff st.base := by
                    have := hst.coeff_base_eq (x - st.base) (by omega)
                    rwa [Nat.add_sub_cancel' hxb.1] at this
                  have hb_le : st.coeff st.base ≤ tau M₀ st.q / 2 := by
                    nlinarith [hst.pair_sq_le, hst.coeff_nonneg st.base, sq_nonneg (st.coeff st.v)]
                  linarith
                · rwa [rawStep_coeff_other hxv hxb]
            change S₂.card + 1 = S₁.card; rw [hS2_eq, Finset.card_erase_add_one hv_in]
          have hcard_cast : (activeCard M₀ st' : ℝ) = (activeCard M₀ st : ℝ) - 1 := by
            have : (activeCard M₀ st' : ℝ) + 1 = (activeCard M₀ st : ℝ) := by
              exact_mod_cast hcard_sub
            linarith
          dsimp [statePot]; rw [hqsame, hr_next0, hcard_cast]; linarith
        · have hqlt : st.q < st'.q :=
            lt_of_le_of_ne ((stageSeq_mono_q_base hM₀ htail hb2).1 (Nat.le_succ k)) (Ne.symm hqsame)
          have htau_half : tau M₀ st'.q ≤ tau M₀ st.q / 2 := by
            have h1 := tau_antitone hM₀ (Nat.succ_le_of_lt hqlt); rwa [tau_succ] at h1
          have h16_ge : 32 / tau M₀ st.q ≤ 16 / tau M₀ st'.q := by
            rw [div_le_div_iff₀ hτpos (tau_pos hM₀ st'.q)]; linarith
          have hk1 : (1 : ℝ) ≤ activeCard M₀ st := by
            exact_mod_cast Finset.card_pos.mpr
              ⟨st.v, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv_lt, hst.coeff_v_gt⟩⟩
          have hst_le : statePot M₀ st ≤ 32 / tau M₀ st.q - b (N + k) := by
            dsimp [statePot]; nlinarith
          linarith [(statePot_bounds hM₀ hst_next).1]
    dsimp [totalPot]; linarith
  · have hst'_eq : stageSeq b M₀ N (k + 1) = st := by
      change normalizeState M₀ (rawStepState b M₀ (N + k) st) = st
      rw [show rawStepState b M₀ (N + k) st = st by
          dsimp [rawStepState]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hrot]
      dsimp [normalizeState]; exact ite_eq_left_iff.mpr fun h ↦ absurd hst.coeff_v_gt h
    dsimp [totalPot]; rw [hst'_eq, Finset.sum_range_succ, mul_add]
    have hterm : b (N + k) ≤ 8 / tau M₀ st.q * b (N + k) ^ 2 := by
      by_cases h0 : b (N + k) = 0
      · rw [h0]; positivity
      · have hbpos : 0 < b (N + k) := lt_of_le_of_ne (hb0 _) (Ne.symm h0)
        have hge : tau M₀ st.q / 8 ≤ b (N + k) := by
          by_contra hlt; exact hrot ⟨hbpos, not_le.mp hlt⟩
        have h1 : 1 ≤ (8 / tau M₀ st.q) * b (N + k) := by
          rw [div_mul_eq_mul_div, one_le_div hτpos]; linarith
        nlinarith
    linarith

lemma partial_sum_b_le {b : ℕ → ℝ} {M₀ N : ℕ} (hM₀ : 16 ≤ M₀) (hb0 : ∀ n, 0 ≤ b n)
    (htail : ∑' j : ℕ, b (N + j) ^ 2 ≤ 1 / 100000) (hb2 : Summable (fun n ↦ b n ^ 2)) (k : ℕ) :
    ∑ j ∈ Finset.range k, b (N + j) ≤ 33 / tau M₀ (stageSeq b M₀ N k).q := by
  have htel : ∀ m, totalPot b M₀ N 0 + ∑ j ∈ Finset.range m, b (N + j) ≤
      totalPot b M₀ N m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ]; linarith [totalPot_step_ge hM₀ hb0 htail hb2 m]
  have h0_nn : 0 ≤ totalPot b M₀ N 0 := by
    have hb := (statePot_bounds hM₀ (initState_valid hM₀)).1
    dsimp [totalPot, stageSeq]; rw [mul_zero, add_zero]
    rw [show (initState M₀).q = 0 from rfl] at hb
    linarith [div_pos (by norm_num : (0 : ℝ) < 16) (tau_pos hM₀ 0)]
  have hpot_le := (statePot_bounds hM₀ (stageSeq_valid_and_energy hM₀ htail hb2 k).1).2
  have hτpos : 0 < tau M₀ (stageSeq b M₀ N k).q := tau_pos hM₀ _
  have hmul : (8 / tau M₀ (stageSeq b M₀ N k).q) * ∑ j ∈ Finset.range k, b (N + j) ^ 2 ≤
      1 / tau M₀ (stageSeq b M₀ N k).q :=
    (mul_le_mul_of_nonneg_left (tail_sum_le htail hb2 k) (by positivity)).trans (by
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hτpos]; linarith)
  have h33 : 32 / tau M₀ (stageSeq b M₀ N k).q + 1 / tau M₀ (stageSeq b M₀ N k).q =
      33 / tau M₀ (stageSeq b M₀ N k).q := by ring
  have htelk := htel k
  have hk_def : totalPot b M₀ N k = statePot M₀ (stageSeq b M₀ N k) +
      (8 / tau M₀ (stageSeq b M₀ N k).q) * ∑ j ∈ Finset.range k, b (N + j) ^ 2 := rfl
  linarith

lemma tendsto_stageSeq_base_atTop {b : ℕ → ℝ} {M₀ N : ℕ} (hM₀ : 16 ≤ M₀)
    (hb0 : ∀ n, 0 ≤ b n) (hb_div : ¬ Summable b)
    (htail : ∑' j : ℕ, b (N + j) ^ 2 ≤ 1 / 100000) (hb2 : Summable (fun n ↦ b n ^ 2)) :
    Tendsto (fun k ↦ (stageSeq b M₀ N k).base) atTop atTop := by
  classical
  have hmono := stageSeq_mono_q_base hM₀ htail hb2
  have hq_top : Tendsto (fun k ↦ (stageSeq b M₀ N k).q) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro Q; by_contra hnot; push Not at hnot
    have hle : ∀ k, (stageSeq b M₀ N k).q ≤ Q := fun k ↦ by
      obtain ⟨m, hm, hlt⟩ := hnot k; exact (hmono.1 hm).trans hlt.le
    exact hb_div ((summable_nat_add_iff N).mp <|
      (summable_of_sum_range_le (c := 33 / tau M₀ Q) (fun j ↦ hb0 (N + j)) fun k ↦
        (partial_sum_b_le hM₀ hb0 htail hb2 k).trans (div_le_div_of_nonneg_left (by norm_num)
          (tau_pos hM₀ Q) (tau_antitone hM₀ (hle k)))).congr fun j ↦ by rw [Nat.add_comm])
  rw [tendsto_atTop_atTop] at hq_top ⊢; intro B; by_contra hnot; push Not at hnot
  have hleB : ∀ k, (stageSeq b M₀ N k).base ≤ B := fun k ↦ by
    obtain ⟨m, hm, hlt⟩ := hnot k; exact (hmono.2.1 hm).trans hlt.le
  let S : Finset ℕ := (Finset.range (B + 1)).filter (fun m ↦ ∃ k, (stageSeq b M₀ N k).base = m)
  have hSne : S.Nonempty := ⟨(stageSeq b M₀ N 0).base,
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hleB 0)), ⟨0, rfl⟩⟩⟩
  obtain ⟨k₀, hk₀_eq⟩ := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  have hb_const : ∀ k ≥ k₀, (stageSeq b M₀ N k).base = (stageSeq b M₀ N k₀).base := fun k hk ↦
    le_antisymm (by
      rw [hk₀_eq]; exact Finset.le_max' S _ (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hleB k)), ⟨k, rfl⟩⟩)) (hmono.2.1 hk)
  have hq_const : ∀ k ≥ k₀, (stageSeq b M₀ N k).q = (stageSeq b M₀ N k₀).q := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      by_contra hne_q
      have hqlt : (stageSeq b M₀ N m).q < (stageSeq b M₀ N (m + 1)).q :=
        lt_of_le_of_ne (hmono.1 (Nat.le_succ m)) (fun heq ↦ hne_q (heq.symm.trans ih))
      have hjump := hmono.2.2 m hqlt
      have hb1 := hb_const m hm; have hb2' := hb_const (m + 1) (Nat.le_succ_of_le hm); omega
  obtain ⟨k₁, hk₁⟩ := hq_top ((stageSeq b M₀ N k₀).q + 1)
  have hge := hk₁ (max k₀ k₁) (le_max_right _ _)
  have heq := hq_const (max k₀ k₁) (le_max_left _ _); omega

/-! ### 5. Stage Vectors and Rotation Atoms in `L2Nat` -/

/-- Unit vector evenly supported on the four tree coordinates
`base, base + 1, base + 2, base + 3`. -/
def quadVec (base : ℕ) : L2Nat :=
  (1 / 2 : ℝ) • (eNat (treeIdx base) + eNat (treeIdx (base + 1)) +
    eNat (treeIdx (base + 2)) + eNat (treeIdx (base + 3)))

lemma norm_quadVec (base : ℕ) : ‖quadVec base‖ = 1 := by
  have hsq : ‖quadVec base‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]; dsimp [quadVec]; rw [inner_smul_left, inner_smul_right]
    simp only [inner_add_left, inner_add_right, inner_eNat_eNat, treeIdx, starRingEnd_apply,
      star_trivial]; simp; norm_num
  nlinarith [norm_nonneg (quadVec base)]

lemma inner_tree_quadVec (base x : ℕ) :
    ⟪eNat (treeIdx x), quadVec base⟫_ℝ = if base ≤ x ∧ x < base + 4 then (1 / 2 : ℝ) else 0 := by
  dsimp [quadVec]
  rw [inner_smul_right, inner_add_right, inner_add_right, inner_add_right,
    inner_eNat_eNat, inner_eNat_eNat, inner_eNat_eNat, inner_eNat_eNat]
  simp only [treeIdx, show ∀ a b : ℕ, 3 * a + 3 = 3 * b + 3 ↔ a = b by intro a b; omega]
  split_ifs <;> first | omega | norm_num

lemma inner_nonTree_quadVec (base m : ℕ) (hm : ∀ x, m ≠ treeIdx x) :
    ⟪eNat m, quadVec base⟫_ℝ = 0 := by
  dsimp [quadVec]
  rw [inner_smul_right, inner_add_right, inner_add_right, inner_add_right,
    inner_eNat_eNat, inner_eNat_eNat, inner_eNat_eNat, inner_eNat_eNat]
  simp [hm base, hm (base + 1), hm (base + 2), hm (base + 3)]

lemma norm_inner_quadVec_le (base : ℕ) (z : L2Nat) :
    ‖⟪quadVec base, z⟫_ℝ‖ ≤
      (1 / 2 : ℝ) * (‖⟪eNat (treeIdx base), z⟫_ℝ‖ + ‖⟪eNat (treeIdx (base + 1)), z⟫_ℝ‖ +
        ‖⟪eNat (treeIdx (base + 2)), z⟫_ℝ‖ + ‖⟪eNat (treeIdx (base + 3)), z⟫_ℝ‖) := by
  dsimp [quadVec]
  rw [inner_smul_left, inner_add_left, inner_add_left, inner_add_left, starRingEnd_apply,
    star_trivial, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  set a0 := ⟪eNat (treeIdx base), z⟫_ℝ; set a1 := ⟪eNat (treeIdx (base + 1)), z⟫_ℝ
  set a2 := ⟪eNat (treeIdx (base + 2)), z⟫_ℝ; set a3 := ⟪eNat (treeIdx (base + 3)), z⟫_ℝ
  linarith [abs_add_le (a0 + a1 + a2) a3, abs_add_le (a0 + a1) a2, abs_add_le a0 a1]

/-- Dictionary rotation atom at step `k` in the plane spanned by `eNat (treeIdx st.v)` and
`quadVec st.base`. -/
def rotAtom (b : ℕ → ℝ) (M₀ N k : ℕ) : L2Nat :=
  let st := stageSeq b M₀ N k; let cu := st.coeff st.v; let cw := 2 * st.coeff st.base
  let ρ := Real.sqrt (cu ^ 2 + cw ^ 2); let s := b (N + k) / ρ; let c := Real.sqrt (1 - s ^ 2)
  (s * (cu / ρ) + c * (cw / ρ)) • eNat (treeIdx st.v) +
    (s * (cw / ρ) - c * (cu / ρ)) • quadVec st.base

lemma norm_rotAtom {b : ℕ → ℝ} {M₀ N k : ℕ} (hM₀ : 16 ≤ M₀)
    (htail : ∑' j : ℕ, b (N + j) ^ 2 ≤ 1 / 100000) (hb2 : Summable (fun n ↦ b n ^ 2))
    (hrot : isRotStep b M₀ (N + k) (stageSeq b M₀ N k)) : ‖rotAtom b M₀ N k‖ = 1 := by
  have hst := (stageSeq_valid_and_energy hM₀ htail hb2 k).1
  have hr := rot2d_props (tau_pos hM₀ (stageSeq b M₀ N k).q) hst.coeff_v_gt
    (by linarith [hst.coeff_nonneg (stageSeq b M₀ N k).base]) hst.pair_sq_le hrot.1 hrot.2
  have horth : ⟪eNat (treeIdx (stageSeq b M₀ N k).v), quadVec (stageSeq b M₀ N k).base⟫_ℝ = 0 := by
    rw [inner_tree_quadVec]; have hv := hst.v_lt_base; exact ite_eq_right_iff.mpr fun h ↦ by omega
  have hsq : ‖rotAtom b M₀ N k‖ ^ 2 = 1 := by
    dsimp [rotAtom]
    rw [norm_add_sq_real, inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero,
      mul_zero, add_zero, norm_smul, norm_smul, norm_eNat, norm_quadVec, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    exact hr.2.2.2.1
  nlinarith [norm_nonneg (rotAtom b M₀ N k)]

lemma norm_inner_rotAtom_le {b : ℕ → ℝ} {M₀ N k : ℕ} (hM₀ : 16 ≤ M₀)
    (htail : ∑' j : ℕ, b (N + j) ^ 2 ≤ 1 / 100000) (hb2 : Summable (fun n ↦ b n ^ 2))
    (hrot : isRotStep b M₀ (N + k) (stageSeq b M₀ N k)) (z : L2Nat) :
    ‖⟪rotAtom b M₀ N k, z⟫_ℝ‖ ≤
      ‖⟪eNat (treeIdx (stageSeq b M₀ N k).v), z⟫_ℝ‖ +
        ‖⟪quadVec (stageSeq b M₀ N k).base, z⟫_ℝ‖ := by
  have hst := (stageSeq_valid_and_energy hM₀ htail hb2 k).1
  have hr := rot2d_props (tau_pos hM₀ (stageSeq b M₀ N k).q) hst.coeff_v_gt
    (by linarith [hst.coeff_nonneg (stageSeq b M₀ N k).base]) hst.pair_sq_le hrot.1 hrot.2
  dsimp [rotAtom]
  rw [inner_add_left, inner_smul_left, inner_smul_left, starRingEnd_apply, star_trivial,
    starRingEnd_apply, star_trivial]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hr.2.2.2.2.1 (abs_nonneg _)).trans (one_mul _).le
  · rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hr.2.2.2.2.2.1 (abs_nonneg _)).trans (one_mul _).le

lemma inner_rotAtom_eq_zero_of_inner_tree_eq_zero (b : ℕ → ℝ) (M₀ N k : ℕ) {z : L2Nat}
    (hz : ∀ x, ⟪eNat (treeIdx x), z⟫_ℝ = 0) : ⟪rotAtom b M₀ N k, z⟫_ℝ = 0 := by
  dsimp [rotAtom, quadVec]
  rw [inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
    inner_add_left, inner_add_left, inner_add_left, hz, hz, hz, hz, hz]
  simp

/-- Finite tree-coordinate vector realizing `stageSeq b M₀ N k` inside `L2Nat`. -/
def stageVec (b : ℕ → ℝ) (M₀ N k : ℕ) : L2Nat :=
  ∑ x ∈ Finset.range (stageSeq b M₀ N k).nextFresh, (stageSeq b M₀ N k).coeff x • eNat (treeIdx x)

lemma inner_stageVec_eq_zero_of_inner_tree_eq_zero (b : ℕ → ℝ) (M₀ N k : ℕ) {z : L2Nat}
    (hz : ∀ x, ⟪eNat (treeIdx x), z⟫_ℝ = 0) : ⟪stageVec b M₀ N k, z⟫_ℝ = 0 := by
  dsimp [stageVec]; rw [sum_inner]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [inner_smul_left, hz j, mul_zero]

private lemma inner_eNat_stageVec (b : ℕ → ℝ) (M₀ N k m : ℕ) :
    ⟪eNat m, stageVec b M₀ N k⟫_ℝ =
      if m ≥ 3 ∧ m % 3 = 0 ∧ (m - 3) / 3 < (stageSeq b M₀ N k).nextFresh then
        (stageSeq b M₀ N k).coeff ((m - 3) / 3) else 0 := by
  dsimp [stageVec]; rw [inner_sum]
  by_cases hm : m ≥ 3 ∧ m % 3 = 0 ∧ (m - 3) / 3 < (stageSeq b M₀ N k).nextFresh
  · simp only [hm, and_self, ↓reduceIte]; set x₀ := (m - 3) / 3
    have hm_eq : m = treeIdx x₀ := by dsimp [treeIdx, x₀]; omega
    rw [Finset.sum_eq_single x₀]
    · rw [inner_smul_right, hm_eq, inner_eNat_eNat]; simp
    · intro x _ hxne; rw [inner_smul_right, hm_eq, inner_eNat_eNat]
      simp [show treeIdx x₀ ≠ treeIdx x by dsimp [treeIdx]; omega]
    · intro hnot; exact (hnot (Finset.mem_range.mpr hm.2.2)).elim
  · simp only [hm, ↓reduceIte]; refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hne : m ≠ treeIdx x := fun heq ↦ by
      dsimp [treeIdx] at heq; have := Finset.mem_range.mp hx
      exact hm ⟨by omega, by omega, by omega⟩
    rw [inner_smul_right, inner_eNat_eNat]; simp [hne]

lemma inner_tree_stageVec {b : ℕ → ℝ} {M₀ N k : ℕ} (hM₀ : 16 ≤ M₀)
    (htail : ∑' j : ℕ, b (N + j) ^ 2 ≤ 1 / 100000) (hb2 : Summable (fun n ↦ b n ^ 2)) (x : ℕ) :
    ⟪eNat (treeIdx x), stageVec b M₀ N k⟫_ℝ = (stageSeq b M₀ N k).coeff x := by
  rw [inner_eNat_stageVec]; have hst := (stageSeq_valid_and_energy hM₀ htail hb2 k).1
  by_cases hx : x < (stageSeq b M₀ N k).nextFresh
  · have hc : treeIdx x ≥ 3 ∧ treeIdx x % 3 = 0 ∧
        (treeIdx x - 3) / 3 < (stageSeq b M₀ N k).nextFresh := by dsimp [treeIdx]; omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h]; congr 1; dsimp [treeIdx]; omega
  · have hc : ¬ (treeIdx x ≥ 3 ∧ treeIdx x % 3 = 0 ∧
        (treeIdx x - 3) / 3 < (stageSeq b M₀ N k).nextFresh) := by dsimp [treeIdx]; omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc]; exact (hst.coeff_zero x (not_lt.mp hx)).symm

lemma inner_nonTree_stageVec (b : ℕ → ℝ) (M₀ N k m : ℕ) (hm : ∀ x, m ≠ treeIdx x) :
    ⟪eNat m, stageVec b M₀ N k⟫_ℝ = 0 := by
  rw [inner_eNat_stageVec]
  exact ite_eq_right_iff.mpr fun ⟨h1, h2, _⟩ ↦ (hm ((m - 3) / 3) (by dsimp [treeIdx]; omega)).elim

lemma stageVec_norm_sq (b : ℕ → ℝ) (M₀ N k : ℕ) :
    ‖stageVec b M₀ N k‖ ^ 2 =
      ∑ x ∈ Finset.range (stageSeq b M₀ N k).nextFresh, (stageSeq b M₀ N k).coeff x ^ 2 := by
  dsimp [stageVec]; set nf := (stageSeq b M₀ N k).nextFresh; set f := (stageSeq b M₀ N k).coeff
  induction nf with
  | zero => simp
  | succ m ih =>
    have horth : ⟪∑ x ∈ Finset.range m, f x • eNat (treeIdx x), f m • eNat (treeIdx m)⟫_ℝ = 0 := by
      rw [sum_inner]; refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [inner_smul_left, inner_smul_right, inner_eNat_eNat]
      simp [show treeIdx x ≠ treeIdx m by dsimp [treeIdx]; have := Finset.mem_range.mp hx; omega]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, norm_add_sq_real, horth, mul_zero,
      add_zero, ih, norm_smul, norm_eNat, mul_one, Real.norm_eq_abs, sq_abs]

lemma stageVec_rotStep {b : ℕ → ℝ} {M₀ N k : ℕ} (hM₀ : 16 ≤ M₀)
    (htail : ∑' j : ℕ, b (N + j) ^ 2 ≤ 1 / 100000) (hb2 : Summable (fun n ↦ b n ^ 2))
    (hrot : isRotStep b M₀ (N + k) (stageSeq b M₀ N k)) :
    ⟪rotAtom b M₀ N k, stageVec b M₀ N k⟫_ℝ = b (N + k) ∧
      stageVec b M₀ N (k + 1) = stageVec b M₀ N k - b (N + k) • rotAtom b M₀ N k := by
  classical
  have hst := (stageSeq_valid_and_energy hM₀ htail hb2 k).1
  set st := stageSeq b M₀ N k; set cu := st.coeff st.v; set cw := 2 * st.coeff st.base
  set ρ := Real.sqrt (cu ^ 2 + cw ^ 2); set s := b (N + k) / ρ; set c := Real.sqrt (1 - s ^ 2)
  have hr := rot2d_props (tau_pos hM₀ st.q) hst.coeff_v_gt
    (by linarith [hst.coeff_nonneg st.base]) hst.pair_sq_le hrot.1 hrot.2
  have hρpos : 0 < ρ := hr.1; have hρsq : ρ ^ 2 = cu ^ 2 + cw ^ 2 := hr.2.1
  have hc_sq : c ^ 2 = 1 - s ^ 2 := hr.2.2.1
  have hquad_in : ⟪quadVec st.base, stageVec b M₀ N k⟫_ℝ = cw := by
    dsimp [quadVec]
    rw [inner_smul_left, inner_add_left, inner_add_left, inner_add_left,
      inner_tree_stageVec hM₀ htail hb2, inner_tree_stageVec hM₀ htail hb2,
      inner_tree_stageVec hM₀ htail hb2, inner_tree_stageVec hM₀ htail hb2,
      hst.coeff_base_eq 1 (by omega), hst.coeff_base_eq 2 (by omega),
      hst.coeff_base_eq 3 (by omega), starRingEnd_apply, star_trivial]
    dsimp [cw]; ring
  have hinner : ⟪rotAtom b M₀ N k, stageVec b M₀ N k⟫_ℝ = b (N + k) := by
    dsimp [rotAtom]
    rw [inner_add_left, inner_smul_left, inner_smul_left, inner_tree_stageVec hM₀ htail hb2,
      hquad_in, starRingEnd_apply, star_trivial, starRingEnd_apply, star_trivial]
    have hcalc : (s * (cu / ρ) + c * (cw / ρ)) * cu + (s * (cw / ρ) - c * (cu / ρ)) * cw =
        s * ((cu ^ 2 + cw ^ 2) / ρ) := by field_simp [hρpos.ne']; ring
    rw [hcalc, ← hρsq]; dsimp [s]; field_simp [hρpos.ne']
  refine ⟨hinner, ext_eNat fun m ↦ ?_⟩
  rw [inner_sub_right, inner_smul_right]
  by_cases hm : ∃ x, m = treeIdx x
  · obtain ⟨x, rfl⟩ := hm
    rw [inner_tree_stageVec hM₀ htail hb2, inner_tree_stageVec hM₀ htail hb2]
    have hcoeff_next : (stageSeq b M₀ N (k + 1)).coeff x =
        (rawStepState b M₀ (N + k) st).coeff x := by
      change (normalizeState M₀ (rawStepState b M₀ (N + k) st)).coeff x = _
      dsimp [normalizeState]; split_ifs <;> rfl
    have hrat : ⟪eNat (treeIdx x), rotAtom b M₀ N k⟫_ℝ =
        (s * (cu / ρ) + c * (cw / ρ)) * (if x = st.v then 1 else 0) +
        (s * (cw / ρ) - c * (cu / ρ)) * (if st.base ≤ x ∧ x < st.base + 4 then 1 / 2 else 0) := by
      dsimp [rotAtom, st, cu, cw, ρ, s, c]
      rw [inner_add_right, inner_smul_right, inner_smul_right, inner_eNat_eNat, inner_tree_quadVec]
      simp only [treeIdx, show ∀ a d : ℕ, 3 * a + 3 = 3 * d + 3 ↔ a = d by intro a d; omega]
    rw [hcoeff_next, hrat]; change (rawStepState b M₀ (N + k) st).coeff x = st.coeff x - _
    have hsρ : s * ρ = b (N + k) := div_mul_cancel₀ _ hρpos.ne'
    have hv_lt := hst.v_lt_base
    by_cases hxv : x = st.v
    · subst hxv
      have hraw_v : (rawStepState b M₀ (N + k) st).coeff st.v = c * (c * cu - s * cw) := by
        dsimp [rawStepState]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hrot h]
        simp [cu, cw, ρ, s, c]
      rw [hraw_v]; simp only [↓reduceIte, show ¬ (st.base ≤ st.v ∧ st.v < st.base + 4) by omega,
        mul_one, mul_zero, add_zero]
      have : b (N + k) * (s * (cu / ρ) + c * (cw / ρ)) = s ^ 2 * cu + s * c * cw := by
        rw [← hsρ]; field_simp [hρpos.ne']
      rw [this]; linear_combination cu * hc_sq
    · by_cases hxb : st.base ≤ x ∧ x < st.base + 4
      · have hraw_b : (rawStepState b M₀ (N + k) st).coeff x = c * (c * cw + s * cu) / 2 := by
          dsimp [rawStepState]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hrot h]
          simp [hxv, hxb, cu, cw, ρ, s, c]
        have hx_eq : st.coeff x = st.coeff st.base := by
          have := hst.coeff_base_eq (x - st.base) (by omega)
          rwa [Nat.add_sub_cancel' hxb.1] at this
        rw [hraw_b, hx_eq]; simp only [hxv, hxb, and_self, ↓reduceIte, mul_zero, zero_add]
        have : b (N + k) * ((s * (cw / ρ) - c * (cu / ρ)) * (1 / 2)) =
            (s ^ 2 * cw - s * c * cu) / 2 := by rw [← hsρ]; field_simp [hρpos.ne']
        rw [this]; dsimp [cw]; linear_combination (st.coeff st.base) * hc_sq
      · rw [rawStep_coeff_other hxv hxb]; simp [hxv, hxb]
  · push Not at hm
    rw [inner_nonTree_stageVec _ _ _ _ m hm, inner_nonTree_stageVec _ _ _ _ m hm]
    dsimp [rotAtom]
    rw [inner_add_right, inner_smul_right, inner_smul_right, inner_eNat_eNat,
      inner_nonTree_quadVec st.base m hm, ite_eq_right_iff.mpr fun h ↦ absurd h (hm st.v)]
    simp

lemma stageVec_nonRotStep {b : ℕ → ℝ} {M₀ N k : ℕ} (hM₀ : 16 ≤ M₀)
    (htail : ∑' j : ℕ, b (N + j) ^ 2 ≤ 1 / 100000) (hb2 : Summable (fun n ↦ b n ^ 2))
    (hnot : ¬ isRotStep b M₀ (N + k) (stageSeq b M₀ N k)) :
    stageVec b M₀ N (k + 1) = stageVec b M₀ N k := by
  classical
  have hst := (stageSeq_valid_and_energy hM₀ htail hb2 k).1
  have hseq : stageSeq b M₀ N (k + 1) = stageSeq b M₀ N k := by
    change normalizeState M₀ (rawStepState b M₀ (N + k) (stageSeq b M₀ N k)) = _
    rw [show rawStepState b M₀ (N + k) (stageSeq b M₀ N k) = stageSeq b M₀ N k by
        dsimp [rawStepState]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    dsimp [normalizeState]; exact ite_eq_left_iff.mpr fun h ↦ absurd hst.coeff_v_gt h
  dsimp [stageVec]; rw [hseq]

end Papers.arxiv_2312_17574
end
end
