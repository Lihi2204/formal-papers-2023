module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Arndt, Josh Ascher, Kirk Pruhs, "An
   $O(\log n)$-Competitive Posted-Price Algorithm for Online Matching on the Line",
   arXiv:2310.12394, https://arxiv.org/abs/2310.12394. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Papers.arxiv_2310_12394.Defs
public import Papers.arxiv_2310_12394.Harmonic
public import Papers.arxiv_2310_12394.HarmonicPotential
public import Papers.arxiv_2310_12394.LineMatching

import CslibFrontier.Probability.PMF.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Doubled Harmonic, Adjustment Operation, Modified Doubled Harmonic, and Observation 2.1

Formalizes the algorithms and well-definedness observation from Sections 1–2 of
Stephen Arndt, Josh Ascher, and Kirk Pruhs,
*"An $O(\log n)$-Competitive Posted-Price Algorithm for Online Matching on the Line"*
(`arXiv:2310.12394`):

## Main definitions

* `estimateExp`, `estimateZ`: geometric power-of-10 estimate $Z = 10^j$ of `OPT(t)`
  (`main.tex:226-227,497`).
* `IsTriggerPoint`, `IsNonTriggerPoint`, `leftAnchor`, `rightAnchor`: trigger predicate and
  neighboring non-trigger anchors $y_\ell, y_r$ (`main.tex:381-387`).
* `adjustmentOp`: Adjustment Operation (`def:adjustment-op`, `main.tex:271-276`).
* `dhStep`: Doubled Harmonic (`def:dh`, `main.tex:218-266`).
* `mdhNonTriggerRightProb`, `mdhIntervalRightProb`, `mdhAssignPMF`, `mdhCoupledNonTriggerStep`,
  `mdhRun`: Modified Doubled Harmonic (`def:mdh`, `main.tex:353-401`).

## Main results

* `obs_well_defined_left`, `obs_well_defined_right`, `obs_well_defined_stationary`:
  Observation `obs:well_defined` (`main.tex:406-418`), parts (a), (b), and (c).
* `mdhCoupledNonTriggerStep_fst`: first marginal of the coupled non-trigger step equals
  `mdhAssignPMF`.
* `mdhCoupledNonTriggerStep_snd`: second marginal of the coupled non-trigger step equals
  `harmonicStep`.
-/

public section

namespace Papers.arxiv_2310_12394

open scoped ENNReal

/-! ### Power-of-10 OPT estimate `Z = 10^k` -/

section EstimateZ

private theorem exists_pow_ten_gt (x : ℝ) : ∃ k : ℕ, x < (10 : ℝ) ^ k := by
  rcases exists_nat_gt x with ⟨m, hm⟩
  refine ⟨m, lt_of_lt_of_le hm ?_⟩
  have hpow : ∀ k : ℕ, k ≤ 10 ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by decide)
      calc k + 1 ≤ 10 ^ k + 1 := Nat.add_le_add_right ih 1
        _ ≤ 10 ^ k * 10 := by omega
        _ = 10 ^ (k + 1) := by ring
  exact_mod_cast hpow m

/-- Minimal exponent `k : ℕ` with `opt < 10^k` (giving `k = 0`, `Z = 1` when `opt < 1`, and
`10^(k-1) ≤ opt < 10^k` when `opt ≥ 1`; `main.tex:226-227,497`). -/
public noncomputable def estimateExp (opt : ℝ) : ℕ :=
  let _ : DecidablePred (fun k : ℕ ↦ opt < (10 : ℝ) ^ k) := Classical.decPred _
  Nat.find (exists_pow_ten_gt opt)

/-- Geometric estimate `Z = 10 ^ estimateExp opt` of `OPT`. -/
@[expose] public noncomputable def estimateZ (opt : ℝ) : ℝ :=
  (10 : ℝ) ^ estimateExp opt

/-- Formula for `estimateZ opt` as a power of `10`. -/
public theorem estimateZ_eq_pow (opt : ℝ) : estimateZ opt = (10 : ℝ) ^ estimateExp opt := rfl

/-- `opt < estimateZ opt` always holds. -/
public theorem lt_estimateZ (opt : ℝ) : opt < estimateZ opt := by
  unfold estimateZ estimateExp
  exact Nat.find_spec (exists_pow_ten_gt opt)

/-- Minimality: for any `k < estimateExp opt`, `(10 : ℝ) ^ k ≤ opt`. -/
public theorem pow_ten_le_of_lt_estimateExp {opt : ℝ} {k : ℕ} (hk : k < estimateExp opt) :
    (10 : ℝ) ^ k ≤ opt := by
  unfold estimateExp at hk
  exact not_lt.mp (Nat.find_min (exists_pow_ten_gt opt) hk)

/-- `estimateExp opt = 0` iff `opt < 1`. -/
public theorem estimateExp_eq_zero_iff {opt : ℝ} : estimateExp opt = 0 ↔ opt < 1 := by
  constructor
  · intro h0
    have := lt_estimateZ opt
    simpa [estimateZ, h0] using this
  · intro hlt
    by_contra hne
    have hpos : 0 < estimateExp opt := Nat.pos_of_ne_zero hne
    have hle := pow_ten_le_of_lt_estimateExp hpos
    simp at hle
    linarith

/-- If `1 ≤ opt`, then `estimateZ opt / 10 ≤ opt`. -/
public theorem estimateZ_div_ten_le {opt : ℝ} (h1 : 1 ≤ opt) :
    estimateZ opt / 10 ≤ opt := by
  have hne : estimateExp opt ≠ 0 := by
    intro h0
    linarith [estimateExp_eq_zero_iff.mp h0]
  have hlt : estimateExp opt - 1 < estimateExp opt :=
    Nat.sub_lt (Nat.pos_of_ne_zero hne) Nat.one_pos
  have hle := pow_ten_le_of_lt_estimateExp hlt
  have hpow : estimateZ opt = (10 : ℝ) ^ (estimateExp opt - 1) * 10 := by
    unfold estimateZ
    rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hne)]
  linarith

/-- `estimateZ opt ≥ 1` and hence strictly positive. -/
public theorem one_le_estimateZ (opt : ℝ) : 1 ≤ estimateZ opt := by
  unfold estimateZ
  exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)

/-- `0 < estimateZ opt`. -/
public theorem estimateZ_pos (opt : ℝ) : 0 < estimateZ opt :=
  lt_of_lt_of_le zero_lt_one (one_le_estimateZ opt)

/-- `estimateExp` is monotone in `opt`. -/
public theorem estimateExp_mono {a b : ℝ} (hab : a ≤ b) :
    estimateExp a ≤ estimateExp b := by
  by_contra hgt
  have hlt : estimateExp b < estimateExp a := lt_of_not_ge hgt
  have h1 := pow_ten_le_of_lt_estimateExp hlt
  have h2 := lt_estimateZ b
  unfold estimateZ at h2
  linarith

/-- `estimateZ` is monotone in `opt`. -/
public theorem estimateZ_mono {a b : ℝ} (hab : a ≤ b) :
    estimateZ a ≤ estimateZ b := by
  unfold estimateZ
  exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (estimateExp_mono hab)

/-- If `opt₁ ≤ opt₂` and `opt₂ < estimateZ opt₁`, then `estimateExp opt₂ = estimateExp opt₁`. -/
public theorem estimateExp_eq_of_lt_estimateZ {opt₁ opt₂ : ℝ} (hle : opt₁ ≤ opt₂)
    (hlt : opt₂ < estimateZ opt₁) : estimateExp opt₂ = estimateExp opt₁ := by
  apply le_antisymm
  · by_contra hgt
    have := pow_ten_le_of_lt_estimateExp (lt_of_not_ge hgt)
    unfold estimateZ at hlt
    linarith
  · exact estimateExp_mono hle

end EstimateZ

/-! ### Trigger points and non-trigger anchors (`y_ℓ`, `y_r`) -/

section TriggerAnchors

variable {n : ℕ}

/-- Append a request `r : Fin n` to a history `hist : Fin t → Fin n`. -/
@[expose] public def histSnoc {t : ℕ} (hist : Fin t → Fin n) (r : Fin n) : Fin (t + 1) → Fin n :=
  Fin.snoc (α := fun _ ↦ Fin n) hist r

/-- The last entry of `histSnoc hist r` is `r`. -/
public theorem histSnoc_last {t : ℕ} (hist : Fin t → Fin n) (r : Fin n) :
    histSnoc hist r (Fin.last t) = r :=
  Fin.snoc_last (α := fun _ ↦ Fin n) r hist

/-- Earlier entries of `histSnoc hist r` agree with `hist`. -/
public theorem histSnoc_castSucc {t : ℕ} (hist : Fin t → Fin n) (r : Fin n) (j : Fin t) :
    histSnoc hist r j.castSucc = hist j :=
  Fin.snoc_castSucc (α := fun _ ↦ Fin n) r hist j

/-- Predicate that a request arriving at server `r` after `hist` is a **trigger point** for
estimate `Z` (`main.tex:244,427`): `OPT(hist ++ [r]) ≥ Z`. -/
@[expose] public def IsTriggerPoint (S : ServerConfig n) (Z : ℝ) {t : ℕ} (hist : Fin t → Fin n)
    (ht : t < n) (r : Fin n) : Prop :=
  Z ≤ optPrefixCost S.loc (S.loc ∘ histSnoc hist r) ht

/-- Characterization of `IsTriggerPoint`. -/
public theorem isTriggerPoint_iff (S : ServerConfig n) (Z : ℝ) {t : ℕ} (hist : Fin t → Fin n)
    (ht : t < n) (r : Fin n) :
    IsTriggerPoint S Z hist ht r ↔ Z ≤ optPrefixCost S.loc (S.loc ∘ histSnoc hist r) ht :=
  Iff.rfl

/-- Predicate that `r` is a **non-trigger point** for estimate `Z`: `OPT(hist ++ [r]) < Z`. -/
@[expose] public def IsNonTriggerPoint (S : ServerConfig n) (Z : ℝ) {t : ℕ} (hist : Fin t → Fin n)
    (ht : t < n) (r : Fin n) : Prop :=
  optPrefixCost S.loc (S.loc ∘ histSnoc hist r) ht < Z

/-- Characterization of `IsNonTriggerPoint`. -/
public theorem isNonTriggerPoint_iff (S : ServerConfig n) (Z : ℝ) {t : ℕ} (hist : Fin t → Fin n)
    (ht : t < n) (r : Fin n) :
    IsNonTriggerPoint S Z hist ht r ↔ optPrefixCost S.loc (S.loc ∘ histSnoc hist r) ht < Z :=
  Iff.rfl

/-- Trigger and non-trigger are exact negations of each other. -/
public theorem isNonTriggerPoint_iff_not_trigger (S : ServerConfig n) (Z : ℝ) {t : ℕ}
    (hist : Fin t → Fin n) (ht : t < n) (r : Fin n) :
    IsNonTriggerPoint S Z hist ht r ↔ ¬ IsTriggerPoint S Z hist ht r :=
  not_le.symm

/-- Left non-trigger anchor `y_ℓ` (`main.tex:381-383`): the rightmost server `x ∈ [sL, r)` that is
either non-trigger or equals `sL`. -/
public noncomputable def leftAnchor (S : ServerConfig n) (Z : ℝ) {t : ℕ} (hist : Fin t → Fin n)
    (ht : t < n) (sL r : Fin n) (hLr : sL < r) : Fin n :=
  let P : Fin n → Prop := fun x ↦ sL ≤ x ∧ x < r ∧ (IsNonTriggerPoint S Z hist ht x ∨ x = sL)
  (@Finset.filter (Fin n) P (Classical.decPred _) Finset.univ).max'
    ⟨sL, (@Finset.mem_filter (Fin n) P (Classical.decPred _) Finset.univ sL).mpr
      ⟨Finset.mem_univ sL, le_rfl, hLr, Or.inr rfl⟩⟩

/-- Right non-trigger anchor `y_r` (`main.tex:384-387`): the leftmost server `x ∈ (r, sR]` that is
either non-trigger or equals `sR`. -/
public noncomputable def rightAnchor (S : ServerConfig n) (Z : ℝ) {t : ℕ} (hist : Fin t → Fin n)
    (ht : t < n) (sR r : Fin n) (hrR : r < sR) : Fin n :=
  let P : Fin n → Prop := fun x ↦ r < x ∧ x ≤ sR ∧ (IsNonTriggerPoint S Z hist ht x ∨ x = sR)
  (@Finset.filter (Fin n) P (Classical.decPred _) Finset.univ).min'
    ⟨sR, (@Finset.mem_filter (Fin n) P (Classical.decPred _) Finset.univ sR).mpr
      ⟨Finset.mem_univ sR, hrR, le_rfl, Or.inr rfl⟩⟩

/-- Specification of `leftAnchor`. -/
public theorem leftAnchor_spec (S : ServerConfig n) (Z : ℝ) {t : ℕ} (hist : Fin t → Fin n)
    (ht : t < n) {sL r : Fin n} (hLr : sL < r) :
    let yL := leftAnchor S Z hist ht sL r hLr
    sL ≤ yL ∧ yL < r ∧ (IsNonTriggerPoint S Z hist ht yL ∨ yL = sL) ∧
    ∀ x : Fin n, sL ≤ x → x < r → (IsNonTriggerPoint S Z hist ht x ∨ x = sL) → x ≤ yL := by
  let P : Fin n → Prop := fun x ↦ sL ≤ x ∧ x < r ∧ (IsNonTriggerPoint S Z hist ht x ∨ x = sL)
  let F := @Finset.filter (Fin n) P (Classical.decPred _) Finset.univ
  have hmemF : ∀ x : Fin n, x ∈ F ↔ P x := by
    intro x
    rw [@Finset.mem_filter (Fin n) P (Classical.decPred _) Finset.univ x]
    simp
  have hne : F.Nonempty := ⟨sL, (hmemF sL).mpr ⟨le_rfl, hLr, Or.inr rfl⟩⟩
  have hmax : F.max' hne ∈ F := Finset.max'_mem F hne
  rcases (hmemF _).mp hmax with ⟨h1, h2, h3⟩
  refine ⟨h1, h2, h3, fun x hx1 hx2 hx3 ↦ ?_⟩
  exact Finset.le_max' F x ((hmemF x).mpr ⟨hx1, hx2, hx3⟩)

/-- Specification of `rightAnchor`. -/
public theorem rightAnchor_spec (S : ServerConfig n) (Z : ℝ) {t : ℕ} (hist : Fin t → Fin n)
    (ht : t < n) {sR r : Fin n} (hrR : r < sR) :
    let yR := rightAnchor S Z hist ht sR r hrR
    r < yR ∧ yR ≤ sR ∧ (IsNonTriggerPoint S Z hist ht yR ∨ yR = sR) ∧
    ∀ x : Fin n, r < x → x ≤ sR → (IsNonTriggerPoint S Z hist ht x ∨ x = sR) → yR ≤ x := by
  let P : Fin n → Prop := fun x ↦ r < x ∧ x ≤ sR ∧ (IsNonTriggerPoint S Z hist ht x ∨ x = sR)
  let F := @Finset.filter (Fin n) P (Classical.decPred _) Finset.univ
  have hmemF : ∀ x : Fin n, x ∈ F ↔ P x := by
    intro x
    rw [@Finset.mem_filter (Fin n) P (Classical.decPred _) Finset.univ x]
    simp
  have hne : F.Nonempty := ⟨sR, (hmemF sR).mpr ⟨hrR, le_rfl, Or.inr rfl⟩⟩
  have hmin : F.min' hne ∈ F := Finset.min'_mem F hne
  rcases (hmemF _).mp hmin with ⟨h1, h2, h3⟩
  refine ⟨h1, h2, h3, fun x hx1 hx2 hx3 ↦ ?_⟩
  exact Finset.min'_le F x ((hmemF x).mpr ⟨hx1, hx2, hx3⟩)

/-- If all servers in `[u, v]` are trigger points (`sL < u ≤ v < sR`), then `u` and `v` have the
exact same left and right anchors (`main.tex:458-460`). -/
public theorem anchors_eq_on_trigger_block (S : ServerConfig n) (Z : ℝ) {t : ℕ}
    (hist : Fin t → Fin n) (ht : t < n) {sL sR u v : Fin n}
    (hLu : sL < u) (huv : u ≤ v) (hvR : v < sR)
    (htrig : ∀ x : Fin n, u ≤ x → x ≤ v → IsTriggerPoint S Z hist ht x) :
    leftAnchor S Z hist ht sL u hLu = leftAnchor S Z hist ht sL v (lt_of_lt_of_le hLu huv) ∧
    rightAnchor S Z hist ht sR u (lt_of_le_of_lt huv hvR) = rightAnchor S Z hist ht sR v hvR := by
  have huL := leftAnchor_spec S Z hist ht hLu
  have hvL := leftAnchor_spec S Z hist ht (lt_of_lt_of_le hLu huv)
  have huR := rightAnchor_spec S Z hist ht (lt_of_le_of_lt huv hvR)
  have hvR' := rightAnchor_spec S Z hist ht hvR
  constructor
  · apply le_antisymm
    · exact hvL.2.2.2 _ huL.1 (lt_of_lt_of_le huL.2.1 huv) huL.2.2.1
    · have hlt_u : leftAnchor S Z hist ht sL v (lt_of_lt_of_le hLu huv) < u := by
        by_contra hge
        have hux : u ≤ leftAnchor S Z hist ht sL v (lt_of_lt_of_le hLu huv) := not_lt.mp hge
        rcases hvL.2.2.1 with hnt | heq
        · exact (isNonTriggerPoint_iff_not_trigger S Z hist ht _).mp hnt
            (htrig _ hux (le_of_lt hvL.2.1))
        · exact not_lt.mpr (heq ▸ hux) hLu
      exact huL.2.2.2 _ hvL.1 hlt_u hvL.2.2.1
  · apply le_antisymm
    · exact huR.2.2.2 _ (lt_of_le_of_lt huv hvR'.1) hvR'.2.1 hvR'.2.2.1
    · have hv_lt : v < rightAnchor S Z hist ht sR u (lt_of_le_of_lt huv hvR) := by
        by_contra hle
        have hxv : rightAnchor S Z hist ht sR u (lt_of_le_of_lt huv hvR) ≤ v := not_lt.mp hle
        rcases huR.2.2.1 with hnt | heq
        · exact (isNonTriggerPoint_iff_not_trigger S Z hist ht _).mp hnt
            (htrig _ (le_of_lt huR.1) hxv)
        · exact not_lt.mpr (heq ▸ hxv) hvR
      exact hvR'.2.2.2 _ hv_lt huR.2.1 huR.2.2.1

end TriggerAnchors

/-! ### Adjustment Operation (`def:adjustment-op`) and Doubled Harmonic (`def:dh`) -/

section DoubledHarmonic

variable {n : ℕ}

/-- Adjustment Operation (`def:adjustment-op`, `main.tex:271-276`): simulates Harmonic with fixed
threshold `Z` on all requests up through `req`, returning the distribution over simulated
assignments (and hence the resulting imaginary server set). -/
public noncomputable def adjustmentOp (S : ServerConfig n) (Z : ℝ) {t : ℕ}
    (req : Fin t → Fin n) : PMF (Fin t → Fin n) :=
  harmonicRun S Z req

/-- Canonical optimal matching `M : Sι ≃ Sρ` on the line pairing sorted servers `Sι[k] ↦ Sρ[k]`. -/
public noncomputable def sortedMatch (Sρ Sι : Finset (Fin n)) (hcard : Sρ.card = Sι.card) :
    Sι ≃ Sρ :=
  (Sι.orderIsoOfFin rfl).toEquiv.symm.trans
    ((finCongr hcard.symm).trans (Sρ.orderIsoOfFin rfl).toEquiv)

/-- Corrective move of Doubled Harmonic (`main.tex:262-265`): maps `s_i ∈ Sι` to its partner in
the optimal matching `M : Sι ≃ Sρ`. -/
public noncomputable def dhCorrective (Sρ Sι : Finset (Fin n)) (s_i : Fin n) : Fin n :=
  if h : Sρ.card = Sι.card then
    if hi : s_i ∈ Sι then (sortedMatch Sρ Sι h ⟨s_i, hi⟩).1 else s_i
  else s_i

/-- One step of the Doubled Harmonic algorithm (`def:dh`, `main.tex:218-266`) on request `r` after
history `hist`, returning the distribution over assigned real servers in `Sρ`. -/
public noncomputable def dhStep (S : ServerConfig n) (Z : ℝ) {t : ℕ} (hist : Fin t → Fin n)
    (ht : t < n) (Sρ Sι : Finset (Fin n)) (r : Fin n) : PMF (Fin n) :=
  let _ : Decidable (IsTriggerPoint S Z hist ht r) := Classical.dec _
  if IsTriggerPoint S Z hist ht r then
    let Z' := estimateZ (optPrefixCost S.loc (S.loc ∘ histSnoc hist r) ht)
    (adjustmentOp S Z' hist).bind fun μ ↦
      let Sι' : Finset (Fin n) := Finset.univ \ Finset.univ.image μ
      (harmonicStep S Z' Sι' r).map (dhCorrective Sρ Sι')
  else
    (harmonicStep S Z Sι r).map (dhCorrective Sρ Sι)

end DoubledHarmonic

/-! ### Modified Doubled Harmonic (`def:mdh`) and Observation `obs:well_defined` -/

section ModifiedDoubledHarmonic

variable {n : ℕ}

/-- Observation `obs:well_defined` (a) (`main.tex:409`): if `r` appears in a Left Island, then
there is an available server in `Sρ` strictly to its left. -/
public theorem obs_well_defined_left (S : ServerConfig n) (Sρ Sι : Finset (Fin n)) {r : Fin n}
    (hL : InLeftIsland S Sρ Sι (S.loc r)) : ∃ s ∈ Sρ, s < r := by
  have hpos : 0 < countLt S Sρ (S.loc r) :=
    lt_of_le_of_lt (Nat.zero_le _) ((inLeftIsland_iff S Sρ Sι (S.loc r)).mp hL)
  rcases (countLt_pos_iff S Sρ (S.loc r)).mp hpos with ⟨s, hsρ, hslt⟩
  exact ⟨s, hsρ, S.strictMono.lt_iff_lt.mp hslt⟩

/-- Observation `obs:well_defined` (b) (`main.tex:410`): if `r ∉ Sρ` appears in a Right Island
(with `Sρ.card = Sι.card`), then there is an available server in `Sρ` strictly to its right. -/
public theorem obs_well_defined_right (S : ServerConfig n) (Sρ Sι : Finset (Fin n))
    (hcard : Sρ.card = Sι.card) {r : Fin n} (hr : r ∉ Sρ)
    (hR : InRightIsland S Sρ Sι (S.loc r)) : ∃ s ∈ Sρ, r < s := by
  have hle : countLe S Sι (S.loc r) ≤ Sι.card := countLe_le_card S Sι (S.loc r)
  have hR' : countLt S Sρ (S.loc r) < countLe S Sι (S.loc r) :=
    (inRightIsland_iff S Sρ Sι (S.loc r)).mp hR
  have hlt : countLt S Sρ (S.loc r) < Sρ.card := by omega
  rcases (countLt_lt_card_iff S Sρ (S.loc r)).mp hlt with ⟨s, hsρ, hge⟩
  have hne_sr : s ≠ r := fun heq ↦ hr (heq ▸ hsρ)
  exact ⟨s, hsρ, lt_of_le_of_ne (S.strictMono.le_iff_le.mp hge) hne_sr.symm⟩

/-- Observation `obs:well_defined` (c) (`main.tex:411`): if `r` lies in a Stationary Island and has
available servers on each side (with `Sρ.card = Sι.card`), then `r` has imaginary servers in `Sι`
strictly on each side. -/
public theorem obs_well_defined_stationary (S : ServerConfig n) (Sρ Sι : Finset (Fin n))
    (hcard : Sρ.card = Sι.card) {r : Fin n}
    (hleft : ∃ s ∈ Sρ, s < r) (hright : ∃ s ∈ Sρ, r < s)
    (hS : InStationaryIsland S Sρ Sι (S.loc r)) :
    (∃ s ∈ Sι, s < r) ∧ (∃ s ∈ Sι, r < s) := by
  rcases (inStationaryIsland_iff S Sρ Sι (S.loc r)).mp hS with ⟨hcLt, hcLe⟩
  constructor
  · rcases hleft with ⟨s, hsρ, hsr⟩
    have hpos : 0 < countLt S Sρ (S.loc r) :=
      (countLt_pos_iff S Sρ (S.loc r)).mpr ⟨s, hsρ, S.strictMono hsr⟩
    rw [← hcLt] at hpos
    rcases (countLt_pos_iff S Sι (S.loc r)).mp hpos with ⟨u, huι, hult⟩
    exact ⟨u, huι, S.strictMono.lt_iff_lt.mp hult⟩
  · rcases hright with ⟨s, hsρ, hrs⟩
    have hlt : countLt S Sρ (S.loc r) < Sρ.card :=
      (countLt_lt_card_iff S Sρ (S.loc r)).mpr ⟨s, hsρ, (S.strictMono hrs).le⟩
    have hlt_ι : countLe S Sι (S.loc r) < Sι.card := by omega
    rcases (countLe_lt_card_iff S Sι (S.loc r)).mp hlt_ι with ⟨u, huι, hgt⟩
    exact ⟨u, huι, S.strictMono.lt_iff_lt.mp hgt⟩

/-- Right-assignment probability of MDH on a non-trigger server `x ∈ [sL, sR]` between adjacent
available servers `sL < sR` (Cases 1 and 4a–4c of `def:mdh`, `main.tex:358,363-374`). -/
public noncomputable def mdhNonTriggerRightProb (S : ServerConfig n) (Z : ℝ)
    (Sρ Sι : Finset (Fin n)) (sL sR x : Fin n) : ℝ :=
  let _ : Decidable (InLeftIsland S Sρ Sι (S.loc x)) := Classical.dec _
  let _ : Decidable (InRightIsland S Sρ Sι (S.loc x)) := Classical.dec _
  if x = sL then 0
  else if x = sR then 1
  else if InLeftIsland S Sρ Sι (S.loc x) then 0
  else if InRightIsland S Sρ Sι (S.loc x) then 1
  else
    match leftNeighbor Sι x, rightNeighbor Sι x with
    | some iL, some iR => harmonicRightProb (pseudoDist S Z iL x) (pseudoDist S Z x iR)
    | _, _ => 0

/-- `mdhNonTriggerRightProb` always lies in `[0, 1]`. -/
public theorem mdhNonTriggerRightProb_mem_Icc (S : ServerConfig n) (Z : ℝ)
    (Sρ Sι : Finset (Fin n)) (sL sR x : Fin n) :
    0 ≤ mdhNonTriggerRightProb S Z Sρ Sι sL sR x ∧
    mdhNonTriggerRightProb S Z Sρ Sι sL sR x ≤ 1 := by
  unfold mdhNonTriggerRightProb
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · cases leftNeighbor Sι x with
    | none => exact ⟨le_rfl, zero_le_one⟩
    | some iL =>
      cases rightNeighbor Sι x with
      | none => exact ⟨le_rfl, zero_le_one⟩
      | some iR => exact ⟨harmonicRightProb_nonneg _ _, harmonicRightProb_le_one _ _⟩

/-- At `x = sL`, `mdhNonTriggerRightProb = 0`. -/
@[simp] public theorem mdhNonTriggerRightProb_left (S : ServerConfig n) (Z : ℝ)
    (Sρ Sι : Finset (Fin n)) (sL sR : Fin n) :
    mdhNonTriggerRightProb S Z Sρ Sι sL sR sL = 0 := by
  simp [mdhNonTriggerRightProb]

/-- At `x = sR` (when `sL < sR`), `mdhNonTriggerRightProb = 1`. -/
public theorem mdhNonTriggerRightProb_right (S : ServerConfig n) (Z : ℝ)
    (Sρ Sι : Finset (Fin n)) {sL sR : Fin n} (hLR : sL < sR) :
    mdhNonTriggerRightProb S Z Sρ Sι sL sR sR = 1 := by
  simp [mdhNonTriggerRightProb, ne_of_gt hLR]

/-- On a Left Island point `x ∉ {sL, sR}`, `mdhNonTriggerRightProb = 0`. -/
public theorem mdhNonTriggerRightProb_of_leftIsland (S : ServerConfig n) (Z : ℝ)
    (Sρ Sι : Finset (Fin n)) {sL sR x : Fin n} (hxL : x ≠ sL) (hxR : x ≠ sR)
    (hLI : InLeftIsland S Sρ Sι (S.loc x)) :
    mdhNonTriggerRightProb S Z Sρ Sι sL sR x = 0 := by
  simp [mdhNonTriggerRightProb, hxL, hxR, hLI]

/-- On a Right Island point `x ∉ {sL, sR}`, `mdhNonTriggerRightProb = 1`. -/
public theorem mdhNonTriggerRightProb_of_rightIsland (S : ServerConfig n) (Z : ℝ)
    (Sρ Sι : Finset (Fin n)) {sL sR x : Fin n} (hxL : x ≠ sL) (hxR : x ≠ sR)
    (hRI : InRightIsland S Sρ Sι (S.loc x)) :
    mdhNonTriggerRightProb S Z Sρ Sι sL sR x = 1 := by
  have hnotL : ¬ InLeftIsland S Sρ Sι (S.loc x) := fun hLI ↦
    not_inRightIsland_of_inLeftIsland S Sρ Sι (S.loc x) hLI hRI
  simp [mdhNonTriggerRightProb, hxL, hxR, hnotL, hRI]

/-- On a Stationary Island point `x ∉ {sL, sR}` with imaginary neighbors `iL, iR`,
`mdhNonTriggerRightProb = harmonicRightProb (pseudoDist S Z iL x) (pseudoDist S Z x iR)`. -/
public theorem mdhNonTriggerRightProb_of_stationary (S : ServerConfig n) (Z : ℝ)
    (Sρ Sι : Finset (Fin n)) {sL sR x iL iR : Fin n} (hxL : x ≠ sL) (hxR : x ≠ sR)
    (hnotL : ¬ InLeftIsland S Sρ Sι (S.loc x)) (hnotR : ¬ InRightIsland S Sρ Sι (S.loc x))
    (hiL : leftNeighbor Sι x = some iL) (hiR : rightNeighbor Sι x = some iR) :
    mdhNonTriggerRightProb S Z Sρ Sι sL sR x =
      harmonicRightProb (pseudoDist S Z iL x) (pseudoDist S Z x iR) := by
  simp [mdhNonTriggerRightProb, hxL, hxR, hnotL, hnotR, hiL, hiR]

/-- Right-assignment probability of MDH on any server `x ∈ [sL, sR]` (combining Case 1, Case 4,
and Case 5 of `def:mdh`, `main.tex:357-396`). -/
public noncomputable def mdhIntervalRightProb (S : ServerConfig n) (Z : ℝ) {t : ℕ}
    (hist : Fin t → Fin n) (ht : t < n) (Sρ Sι : Finset (Fin n))
    (sL sR x : Fin n) : ℝ :=
  let _ : Decidable (IsNonTriggerPoint S Z hist ht x) := Classical.dec _
  if hLx : sL < x then
    if hxR : x < sR then
      if IsNonTriggerPoint S Z hist ht x then
        mdhNonTriggerRightProb S Z Sρ Sι sL sR x
      else
        let yL := leftAnchor S Z hist ht sL x hLx
        let yR := rightAnchor S Z hist ht sR x hxR
        let pL := mdhNonTriggerRightProb S Z Sρ Sι sL sR yL
        let pR := mdhNonTriggerRightProb S Z Sρ Sι sL sR yR
        let m := (S.loc sL + S.loc sR) / 2
        if pR < 1 / 2 then pR
        else if 1 / 2 < pL then pL
        else if S.loc x < m then pL
        else pR
    else 1
  else 0

/-- Semantic formula for `mdhIntervalRightProb` on an interior non-trigger point `x ∈ (sL, sR)`. -/
public theorem mdhIntervalRightProb_of_nonTrigger (S : ServerConfig n) (Z : ℝ) {t : ℕ}
    (hist : Fin t → Fin n) (ht : t < n) (Sρ Sι : Finset (Fin n))
    {sL sR x : Fin n} (hLx : sL < x) (hxR : x < sR)
    (hnt : IsNonTriggerPoint S Z hist ht x) :
    mdhIntervalRightProb S Z hist ht Sρ Sι sL sR x =
      mdhNonTriggerRightProb S Z Sρ Sι sL sR x := by
  unfold mdhIntervalRightProb
  simp only [hLx, hxR, hnt, ↓reduceDIte, ↓reduceIte]

/-- Semantic formula for `mdhIntervalRightProb` on an interior trigger point `x ∈ (sL, sR)`. -/
public theorem mdhIntervalRightProb_of_trigger (S : ServerConfig n) (Z : ℝ) {t : ℕ}
    (hist : Fin t → Fin n) (ht : t < n) (Sρ Sι : Finset (Fin n))
    {sL sR x : Fin n} (hLx : sL < x) (hxR : x < sR)
    (hnt : ¬ IsNonTriggerPoint S Z hist ht x) :
    let pL := mdhNonTriggerRightProb S Z Sρ Sι sL sR (leftAnchor S Z hist ht sL x hLx)
    let pR := mdhNonTriggerRightProb S Z Sρ Sι sL sR (rightAnchor S Z hist ht sR x hxR)
    mdhIntervalRightProb S Z hist ht Sρ Sι sL sR x =
      if pR < 1 / 2 then pR
      else if 1 / 2 < pL then pL
      else if S.loc x < (S.loc sL + S.loc sR) / 2 then pL
      else pR := by
  unfold mdhIntervalRightProb
  simp only [hLx, hxR, hnt, ↓reduceDIte, ↓reduceIte]

/-- `mdhIntervalRightProb` always lies in `[0, 1]`. -/
public theorem mdhIntervalRightProb_mem_Icc (S : ServerConfig n) (Z : ℝ) {t : ℕ}
    (hist : Fin t → Fin n) (ht : t < n) (Sρ Sι : Finset (Fin n))
    (sL sR x : Fin n) :
    0 ≤ mdhIntervalRightProb S Z hist ht Sρ Sι sL sR x ∧
    mdhIntervalRightProb S Z hist ht Sρ Sι sL sR x ≤ 1 := by
  unfold mdhIntervalRightProb
  split_ifs
  · exact mdhNonTriggerRightProb_mem_Icc S Z Sρ Sι sL sR x
  · dsimp only
    split_ifs
    · exact mdhNonTriggerRightProb_mem_Icc S Z Sρ Sι sL sR _
    · exact mdhNonTriggerRightProb_mem_Icc S Z Sρ Sι sL sR _
    · exact mdhNonTriggerRightProb_mem_Icc S Z Sρ Sι sL sR _
    · exact mdhNonTriggerRightProb_mem_Icc S Z Sρ Sι sL sR _
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- Single-step real-server assignment distribution of Modified Doubled Harmonic (`def:mdh`,
Cases 1–5, `main.tex:357-396`). -/
public noncomputable def mdhAssignPMF (S : ServerConfig n) (Z : ℝ) {t : ℕ}
    (hist : Fin t → Fin n) (ht : t < n) (Sρ Sι : Finset (Fin n)) (r : Fin n) : PMF (Fin n) :=
  if r ∈ Sρ then
    PMF.pure r
  else
    match leftNeighbor Sρ r, rightNeighbor Sρ r with
    | none, some sR => PMF.pure sR
    | some sL, none => PMF.pure sL
    | some sL, some sR =>
      twoPointPMF sL sR (mdhIntervalRightProb S Z hist ht Sρ Sι sL sR r)
    | none, none => PMF.pure r

/-- Case 1 of `def:mdh`: when `r ∈ Sρ`, `mdhAssignPMF` assigns deterministically to `r`. -/
public theorem mdhAssignPMF_of_mem (S : ServerConfig n) (Z : ℝ) {t : ℕ}
    (hist : Fin t → Fin n) (ht : t < n) {Sρ Sι : Finset (Fin n)} {r : Fin n} (hr : r ∈ Sρ) :
    mdhAssignPMF S Z hist ht Sρ Sι r = PMF.pure r := by
  simp [mdhAssignPMF, hr]

/-- Case 2 of `def:mdh`: when `r ∉ Sρ` has no left neighbor and right neighbor `sR`. -/
public theorem mdhAssignPMF_of_left_none (S : ServerConfig n) (Z : ℝ) {t : ℕ}
    (hist : Fin t → Fin n) (ht : t < n) {Sρ Sι : Finset (Fin n)} {r sR : Fin n} (hr : r ∉ Sρ)
    (hL : leftNeighbor Sρ r = none) (hR : rightNeighbor Sρ r = some sR) :
    mdhAssignPMF S Z hist ht Sρ Sι r = PMF.pure sR := by
  simp [mdhAssignPMF, hr, hL, hR]

/-- Case 3 of `def:mdh`: when `r ∉ Sρ` has left neighbor `sL` and no right neighbor. -/
public theorem mdhAssignPMF_of_right_none (S : ServerConfig n) (Z : ℝ) {t : ℕ}
    (hist : Fin t → Fin n) (ht : t < n) {Sρ Sι : Finset (Fin n)} {r sL : Fin n} (hr : r ∉ Sρ)
    (hL : leftNeighbor Sρ r = some sL) (hR : rightNeighbor Sρ r = none) :
    mdhAssignPMF S Z hist ht Sρ Sι r = PMF.pure sL := by
  simp [mdhAssignPMF, hr, hL, hR]

/-- Cases 4–5 of `def:mdh`: when `r ∉ Sρ` has both left neighbor `sL` and right neighbor `sR`. -/
public theorem mdhAssignPMF_of_neighbors (S : ServerConfig n) (Z : ℝ) {t : ℕ}
    (hist : Fin t → Fin n) (ht : t < n) {Sρ Sι : Finset (Fin n)} {r sL sR : Fin n} (hr : r ∉ Sρ)
    (hL : leftNeighbor Sρ r = some sL) (hR : rightNeighbor Sρ r = some sR) :
    mdhAssignPMF S Z hist ht Sρ Sι r =
      twoPointPMF sL sR (mdhIntervalRightProb S Z hist ht Sρ Sι sL sR r) := by
  simp [mdhAssignPMF, hr, hL, hR]

/-- Support of `mdhAssignPMF` is contained in `Sρ` whenever `Sρ.Nonempty`. -/
public theorem mem_support_mdhAssignPMF (S : ServerConfig n) (Z : ℝ) {t : ℕ}
    (hist : Fin t → Fin n) (ht : t < n) {Sρ Sι : Finset (Fin n)} (hSρ : Sρ.Nonempty)
    {r s : Fin n} (hs : s ∈ (mdhAssignPMF S Z hist ht Sρ Sι r).support) : s ∈ Sρ := by
  unfold mdhAssignPMF at hs
  split_ifs at hs with hr
  · rw [PMF.mem_support_pure_iff] at hs; exact hs ▸ hr
  · cases hL : leftNeighbor Sρ r with
    | none =>
      cases hR : rightNeighbor Sρ r with
      | none =>
        exfalso
        rcases hSρ with ⟨a, ha⟩
        have h1 := leftNeighbor_eq_none_iff.mp hL a ha
        have h2 := rightNeighbor_eq_none_iff.mp hR a ha
        exact hr ((le_antisymm h2 h1) ▸ ha)
      | some sR =>
        simp only [hL, hR, PMF.mem_support_pure_iff] at hs
        exact hs ▸ (rightNeighbor_eq_some_iff.mp hR).1
    | some sL =>
      cases hR : rightNeighbor Sρ r with
      | none =>
        simp only [hL, hR, PMF.mem_support_pure_iff] at hs
        exact hs ▸ (leftNeighbor_eq_some_iff.mp hL).1
      | some sR =>
        simp only [hL, hR] at hs
        rcases mem_support_twoPointPMF hs with rfl | rfl
        · exact (leftNeighbor_eq_some_iff.mp hL).1
        · exact (rightNeighbor_eq_some_iff.mp hR).1

/-- Coupled non-trigger step `(s_σ, s_γ)` of MDH and Harmonic (`main.tex:495`): on Stationary
Islands both share the same inverse-pseudo-distance coin flip, while on Cases 1, 2, 3, 4a, 4b
MDH chooses deterministically and `s_γ` is drawn from `harmonicStep`. -/
public noncomputable def mdhCoupledNonTriggerStep (S : ServerConfig n) (Z : ℝ)
    (Sρ Sι : Finset (Fin n)) (r : Fin n) : PMF (Fin n × Fin n) :=
  let _ : Decidable (InLeftIsland S Sρ Sι (S.loc r)) := Classical.dec _
  let _ : Decidable (InRightIsland S Sρ Sι (S.loc r)) := Classical.dec _
  if r ∈ Sρ then
    (harmonicStep S Z Sι r).map (fun s_γ ↦ (r, s_γ))
  else
    match leftNeighbor Sρ r, rightNeighbor Sρ r with
    | none, some sR => (harmonicStep S Z Sι r).map (fun s_γ ↦ (sR, s_γ))
    | some sL, none => (harmonicStep S Z Sι r).map (fun s_γ ↦ (sL, s_γ))
    | some sL, some sR =>
      if InLeftIsland S Sρ Sι (S.loc r) then
        (harmonicStep S Z Sι r).map (fun s_γ ↦ (sL, s_γ))
      else if InRightIsland S Sρ Sι (S.loc r) then
        (harmonicStep S Z Sι r).map (fun s_γ ↦ (sR, s_γ))
      else
        match leftNeighbor Sι r, rightNeighbor Sι r with
        | some iL, some iR =>
          twoPointPMF (sL, iL) (sR, iR)
            (harmonicRightProb (pseudoDist S Z iL r) (pseudoDist S Z r iR))
        | _, _ => (harmonicStep S Z Sι r).map (fun s_γ ↦ (sL, s_γ))
    | none, none => (harmonicStep S Z Sι r).map (fun s_γ ↦ (r, s_γ))

/-- Semantic case formulas for `mdhCoupledNonTriggerStep`: Case 1 (`r ∈ Sρ`). -/
public theorem mdhCoupledNonTriggerStep_of_mem (S : ServerConfig n) (Z : ℝ)
    {Sρ Sι : Finset (Fin n)} {r : Fin n} (hr : r ∈ Sρ) :
    mdhCoupledNonTriggerStep S Z Sρ Sι r =
      PMF.map (fun s_γ ↦ (r, s_γ)) (harmonicStep S Z Sι r) := by
  simp [mdhCoupledNonTriggerStep, hr]

/-- Semantic case formula for `mdhCoupledNonTriggerStep`: Case 2 (`leftNeighbor = none`). -/
public theorem mdhCoupledNonTriggerStep_of_left_none (S : ServerConfig n) (Z : ℝ)
    {Sρ Sι : Finset (Fin n)} {r sR : Fin n} (hr : r ∉ Sρ)
    (hL : leftNeighbor Sρ r = none) (hR : rightNeighbor Sρ r = some sR) :
    mdhCoupledNonTriggerStep S Z Sρ Sι r =
      PMF.map (fun s_γ ↦ (sR, s_γ)) (harmonicStep S Z Sι r) := by
  simp [mdhCoupledNonTriggerStep, hr, hL, hR]

/-- Semantic case formula for `mdhCoupledNonTriggerStep`: Case 3 (`rightNeighbor = none`). -/
public theorem mdhCoupledNonTriggerStep_of_right_none (S : ServerConfig n) (Z : ℝ)
    {Sρ Sι : Finset (Fin n)} {r sL : Fin n} (hr : r ∉ Sρ)
    (hL : leftNeighbor Sρ r = some sL) (hR : rightNeighbor Sρ r = none) :
    mdhCoupledNonTriggerStep S Z Sρ Sι r =
      PMF.map (fun s_γ ↦ (sL, s_γ)) (harmonicStep S Z Sι r) := by
  simp [mdhCoupledNonTriggerStep, hr, hL, hR]

/-- Semantic case formula for `mdhCoupledNonTriggerStep`: Case 4a (Left Island). -/
public theorem mdhCoupledNonTriggerStep_of_leftIsland (S : ServerConfig n) (Z : ℝ)
    {Sρ Sι : Finset (Fin n)} {r sL sR : Fin n} (hr : r ∉ Sρ)
    (hL : leftNeighbor Sρ r = some sL) (hR : rightNeighbor Sρ r = some sR)
    (hLI : InLeftIsland S Sρ Sι (S.loc r)) :
    mdhCoupledNonTriggerStep S Z Sρ Sι r =
      PMF.map (fun s_γ ↦ (sL, s_γ)) (harmonicStep S Z Sι r) := by
  simp [mdhCoupledNonTriggerStep, hr, hL, hR, hLI]

/-- Semantic case formula for `mdhCoupledNonTriggerStep`: Case 4b (Right Island). -/
public theorem mdhCoupledNonTriggerStep_of_rightIsland (S : ServerConfig n) (Z : ℝ)
    {Sρ Sι : Finset (Fin n)} {r sL sR : Fin n} (hr : r ∉ Sρ)
    (hL : leftNeighbor Sρ r = some sL) (hR : rightNeighbor Sρ r = some sR)
    (hRI : InRightIsland S Sρ Sι (S.loc r)) :
    mdhCoupledNonTriggerStep S Z Sρ Sι r =
      PMF.map (fun s_γ ↦ (sR, s_γ)) (harmonicStep S Z Sι r) := by
  have hnotL : ¬ InLeftIsland S Sρ Sι (S.loc r) := fun hLI ↦
    not_inRightIsland_of_inLeftIsland S Sρ Sι (S.loc r) hLI hRI
  simp [mdhCoupledNonTriggerStep, hr, hL, hR, hnotL, hRI]

/-- Semantic case formula for `mdhCoupledNonTriggerStep`: Case 4c (Stationary Island). -/
public theorem mdhCoupledNonTriggerStep_of_stationary (S : ServerConfig n) (Z : ℝ)
    {Sρ Sι : Finset (Fin n)} {r sL sR iL iR : Fin n} (hr : r ∉ Sρ)
    (hL : leftNeighbor Sρ r = some sL) (hR : rightNeighbor Sρ r = some sR)
    (hnotL : ¬ InLeftIsland S Sρ Sι (S.loc r)) (hnotR : ¬ InRightIsland S Sρ Sι (S.loc r))
    (hiL : leftNeighbor Sι r = some iL) (hiR : rightNeighbor Sι r = some iR) :
    mdhCoupledNonTriggerStep S Z Sρ Sι r =
      twoPointPMF (sL, iL) (sR, iR)
        (harmonicRightProb (pseudoDist S Z iL r) (pseudoDist S Z r iR)) := by
  simp [mdhCoupledNonTriggerStep, hr, hL, hR, hnotL, hnotR, hiL, hiR]

/-- The first marginal of `mdhCoupledNonTriggerStep` equals `mdhAssignPMF` on every non-trigger
request `r` (when `Sρ.card = Sι.card`). -/
public theorem mdhCoupledNonTriggerStep_fst (S : ServerConfig n) (Z : ℝ) {t : ℕ}
    (hist : Fin t → Fin n) (ht : t < n) {Sρ Sι : Finset (Fin n)} (hcard : Sρ.card = Sι.card)
    {r : Fin n} (hnt : IsNonTriggerPoint S Z hist ht r) :
    PMF.map Prod.fst (mdhCoupledNonTriggerStep S Z Sρ Sι r) =
      mdhAssignPMF S Z hist ht Sρ Sι r := by
  have hmap_const : ∀ (μ : PMF (Fin n)) (a : Fin n),
      PMF.map Prod.fst (PMF.map (fun s_γ ↦ (a, s_γ)) μ) = PMF.pure a := by
    intro μ a
    rw [PMF.map_comp]
    ext x
    rw [PMF.map_apply, PMF.pure_apply]
    by_cases hx : x = a
    · subst hx
      simpa [tsum_fintype] using PMF.tsum_coe μ
    · simp [hx]
  have hmap_two : ∀ (a b c d : Fin n) (p : ℝ),
      PMF.map Prod.fst (twoPointPMF (a, c) (b, d) p) = twoPointPMF a b p := fun a b c d p ↦
    twoPointPMF_map Prod.fst (a, c) (b, d) p
  unfold mdhCoupledNonTriggerStep mdhAssignPMF
  by_cases hr : r ∈ Sρ
  · simp only [hr, ↓reduceIte]; exact hmap_const _ _
  · simp only [hr, ↓reduceIte]
    cases hL : leftNeighbor Sρ r with
    | none =>
      cases hR : rightNeighbor Sρ r with
      | none => exact hmap_const _ _
      | some sR => exact hmap_const _ _
    | some sL =>
      cases hR : rightNeighbor Sρ r with
      | none => exact hmap_const _ _
      | some sR =>
        dsimp only
        have hLr : sL < r := (leftNeighbor_eq_some_iff.mp hL).2.1
        have hrR : r < sR := (rightNeighbor_eq_some_iff.mp hR).2.1
        have hneL : r ≠ sL := ne_of_gt hLr
        have hneR : r ≠ sR := ne_of_lt hrR
        unfold mdhIntervalRightProb
        simp only [hLr, hrR, hnt, ↓reduceDIte, ↓reduceIte]
        unfold mdhNonTriggerRightProb
        simp only [hneL, hneR, ↓reduceIte]
        split_ifs with hLI hRI
        · rw [hmap_const, twoPointPMF_zero]
        · rw [hmap_const, twoPointPMF_one]
        · have hS : InStationaryIsland S Sρ Sι (S.loc r) :=
            inStationaryIsland_of_not_left_right S Sρ Sι hLI hRI
          rcases obs_well_defined_stationary S Sρ Sι hcard
            ⟨sL, (leftNeighbor_eq_some_iff.mp hL).1, hLr⟩
            ⟨sR, (rightNeighbor_eq_some_iff.mp hR).1, hrR⟩ hS with ⟨⟨u, huι, hur⟩, ⟨v, hvι, hrv⟩⟩
          have hLι_ne : (Sι.filter (· < r)).Nonempty := ⟨u, Finset.mem_filter.mpr ⟨huι, hur⟩⟩
          have hRι_ne : (Sι.filter (r < ·)).Nonempty := ⟨v, Finset.mem_filter.mpr ⟨hvι, hrv⟩⟩
          cases hiL : leftNeighbor Sι r with
          | none =>
            exact absurd (leftNeighbor_eq_none_iff.mp hiL u huι) (not_le.mpr hur)
          | some iL =>
            cases hiR : rightNeighbor Sι r with
            | none =>
              exact absurd (rightNeighbor_eq_none_iff.mp hiR v hvι) (not_le.mpr hrv)
            | some iR =>
              exact hmap_two sL sR iL iR _

/-- The second marginal of `mdhCoupledNonTriggerStep` equals `harmonicStep` (when
`Sρ.card = Sι.card`). -/
public theorem mdhCoupledNonTriggerStep_snd (S : ServerConfig n) (Z : ℝ)
    {Sρ Sι : Finset (Fin n)} (hcard : Sρ.card = Sι.card) (r : Fin n) :
    PMF.map Prod.snd (mdhCoupledNonTriggerStep S Z Sρ Sι r) = harmonicStep S Z Sι r := by
  have hmap_snd : ∀ (μ : PMF (Fin n)) (a : Fin n),
      PMF.map Prod.snd (PMF.map (fun s_γ ↦ (a, s_γ)) μ) = μ := by
    intro μ a
    rw [PMF.map_comp]
    have : Prod.snd ∘ (fun s_γ : Fin n ↦ (a, s_γ)) = id := rfl
    rw [this, PMF.map_id]
  have hmap_two : ∀ (a b c d : Fin n) (p : ℝ),
      PMF.map Prod.snd (twoPointPMF (a, c) (b, d) p) = twoPointPMF c d p := fun a b c d p ↦
    twoPointPMF_map Prod.snd (a, c) (b, d) p
  unfold mdhCoupledNonTriggerStep
  by_cases hr : r ∈ Sρ
  · simp only [hr, ↓reduceIte]; exact hmap_snd _ _
  · simp only [hr, ↓reduceIte]
    cases hL : leftNeighbor Sρ r with
    | none =>
      cases hR : rightNeighbor Sρ r with
      | none => exact hmap_snd _ _
      | some sR => exact hmap_snd _ _
    | some sL =>
      cases hR : rightNeighbor Sρ r with
      | none => exact hmap_snd _ _
      | some sR =>
        dsimp only
        split_ifs with hLI hRI
        · exact hmap_snd _ _
        · exact hmap_snd _ _
        · have hS : InStationaryIsland S Sρ Sι (S.loc r) :=
            inStationaryIsland_of_not_left_right S Sρ Sι hLI hRI
          have hr_not_ι : r ∉ Sι := fun hrι ↦
            not_mem_imag_of_inStationaryIsland S Sρ Sι hS r hrι rfl
          rcases obs_well_defined_stationary S Sρ Sι hcard
            ⟨sL, (leftNeighbor_eq_some_iff.mp hL).1, (leftNeighbor_eq_some_iff.mp hL).2.1⟩
            ⟨sR, (rightNeighbor_eq_some_iff.mp hR).1, (rightNeighbor_eq_some_iff.mp hR).2.1⟩ hS
            with ⟨⟨u, huι, hur⟩, ⟨v, hvι, hrv⟩⟩
          cases hiL : leftNeighbor Sι r with
          | none =>
            exact absurd (leftNeighbor_eq_none_iff.mp hiL u huι) (not_le.mpr hur)
          | some iL =>
            cases hiR : rightNeighbor Sι r with
            | none =>
              exact absurd (rightNeighbor_eq_none_iff.mp hiR v hvι) (not_le.mpr hrv)
            | some iR =>
              dsimp only
              rw [hmap_two, harmonicStep_of_neighbors S Z hr_not_ι hiL hiR]

/-- Full coupled execution of Modified Doubled Harmonic (`def:mdh`, `main.tex:353-401`) on a
request prefix `req : Fin t → Fin n` (`ht : t ≤ n`), returning the joint distribution over
`(σ, Sι)` where `σ : Fin t → Fin n` is the sequence of real server assignments and `Sι` is the
current imaginary server set. -/
public noncomputable def mdhRun (S : ServerConfig n) :
    {t : ℕ} → (req : Fin t → Fin n) → (t ≤ n) → PMF ((Fin t → Fin n) × Finset (Fin n))
  | 0, _, _ => PMF.pure (Fin.elim0, Finset.univ)
  | t + 1, req, ht =>
    let req₀ : Fin t → Fin n := fun q ↦ req q.castSucc
    let ht₀ : t ≤ n := Nat.le_of_succ_le ht
    let Z_prev : ℝ := estimateZ (optPrefixCost S.loc (S.loc ∘ req₀) ht₀)
    let Z_next : ℝ := estimateZ (optPrefixCost S.loc (S.loc ∘ req) ht)
    let r : Fin n := req (Fin.last t)
    let _ : Decidable (IsTriggerPoint S Z_prev req₀ ht r) := Classical.dec _
    (mdhRun S req₀ ht₀).bind fun st ↦
      let Sρ : Finset (Fin n) := Finset.univ \ Finset.univ.image st.1
      if IsTriggerPoint S Z_prev req₀ ht r then
        (mdhAssignPMF S Z_prev req₀ ht Sρ st.2 r).bind fun s_σ ↦
          (adjustmentOp S Z_next req).map fun μ ↦
            (Fin.snoc (α := fun _ ↦ Fin n) st.1 s_σ, Finset.univ \ Finset.univ.image μ)
      else
        (mdhCoupledNonTriggerStep S Z_prev Sρ st.2 r).map fun p ↦
          (Fin.snoc (α := fun _ ↦ Fin n) st.1 p.1, st.2.erase p.2)

/-- Base case of `mdhRun` on `0` requests. -/
public theorem mdhRun_zero (S : ServerConfig n) (req : Fin 0 → Fin n) (ht : 0 ≤ n) :
    mdhRun S req ht = PMF.pure (Fin.elim0, Finset.univ) := by
  unfold mdhRun; rfl

/-- Step recursion of `mdhRun` on a triggering request `req (Fin.last t)`. -/
public theorem mdhRun_succ_trigger (S : ServerConfig n) {t : ℕ} (req : Fin (t + 1) → Fin n)
    (ht : t + 1 ≤ n)
    (htrig : IsTriggerPoint S (estimateZ (optPrefixCost S.loc (S.loc ∘ fun q : Fin t ↦
        req q.castSucc) (Nat.le_of_succ_le ht)))
      (fun q : Fin t ↦ req q.castSucc) ht (req (Fin.last t))) :
    let req₀ : Fin t → Fin n := fun q ↦ req q.castSucc
    let ht₀ : t ≤ n := Nat.le_of_succ_le ht
    let Z_prev : ℝ := estimateZ (optPrefixCost S.loc (S.loc ∘ req₀) ht₀)
    let Z_next : ℝ := estimateZ (optPrefixCost S.loc (S.loc ∘ req) ht)
    mdhRun S req ht =
      (mdhRun S req₀ ht₀).bind fun st ↦
        (mdhAssignPMF S Z_prev req₀ ht (Finset.univ \ Finset.univ.image st.1) st.2
          (req (Fin.last t))).bind fun s_σ ↦
          PMF.map (fun μ ↦ (Fin.snoc (α := fun _ ↦ Fin n) st.1 s_σ,
              Finset.univ \ Finset.univ.image μ))
            (harmonicRun S Z_next req) := by
  dsimp only
  conv_lhs => unfold mdhRun adjustmentOp; dsimp only
  simp only [htrig, ↓reduceIte]

/-- Step recursion of `mdhRun` on a non-triggering request `req (Fin.last t)`. -/
public theorem mdhRun_succ_nonTrigger (S : ServerConfig n) {t : ℕ} (req : Fin (t + 1) → Fin n)
    (ht : t + 1 ≤ n)
    (hnt : IsNonTriggerPoint S (estimateZ (optPrefixCost S.loc (S.loc ∘ fun q : Fin t ↦
        req q.castSucc) (Nat.le_of_succ_le ht)))
      (fun q : Fin t ↦ req q.castSucc) ht (req (Fin.last t))) :
    let req₀ : Fin t → Fin n := fun q ↦ req q.castSucc
    let ht₀ : t ≤ n := Nat.le_of_succ_le ht
    let Z_prev : ℝ := estimateZ (optPrefixCost S.loc (S.loc ∘ req₀) ht₀)
    mdhRun S req ht =
      (mdhRun S req₀ ht₀).bind fun st ↦
        PMF.map (fun p ↦ (Fin.snoc (α := fun _ ↦ Fin n) st.1 p.1, st.2.erase p.2))
          (mdhCoupledNonTriggerStep S Z_prev (Finset.univ \ Finset.univ.image st.1) st.2
            (req (Fin.last t))) := by
  have hnot : ¬ IsTriggerPoint S (estimateZ (optPrefixCost S.loc (S.loc ∘ fun q : Fin t ↦
      req q.castSucc) (Nat.le_of_succ_le ht)))
      (fun q : Fin t ↦ req q.castSucc) ht (req (Fin.last t)) :=
    (isNonTriggerPoint_iff_not_trigger S _ _ ht _).mp hnt
  dsimp only
  conv_lhs => unfold mdhRun; dsimp only
  simp only [hnot, ↓reduceIte]

/-- Support invariant of `mdhRun`: every `(σ, Sι)` in the support satisfies `Function.Injective σ`
and `(Finset.univ \ Finset.univ.image σ).card = Sι.card`. -/
public theorem mem_support_mdhRun_inv (S : ServerConfig n) {t : ℕ} (req : Fin t → Fin n)
    (ht : t ≤ n) {σ : Fin t → Fin n} {Sι : Finset (Fin n)}
    (hmem : (σ, Sι) ∈ (mdhRun S req ht).support) :
    Function.Injective σ ∧ (Finset.univ \ Finset.univ.image σ).card = Sι.card := by
  classical
  induction t generalizing Sι with
  | zero =>
    unfold mdhRun at hmem
    rw [PMF.mem_support_pure_iff] at hmem
    rcases Prod.mk.inj hmem with ⟨rfl, rfl⟩
    refine ⟨fun a ↦ Fin.elim0 a, ?_⟩
    simp
  | succ t ih =>
    let req₀ : Fin t → Fin n := fun q ↦ req q.castSucc
    let ht₀ : t ≤ n := Nat.le_of_succ_le ht
    let Z_prev : ℝ := estimateZ (optPrefixCost S.loc (S.loc ∘ req₀) ht₀)
    let Z_next : ℝ := estimateZ (optPrefixCost S.loc (S.loc ∘ req) ht)
    let r : Fin n := req (Fin.last t)
    unfold mdhRun at hmem
    rw [PMF.mem_support_bind_iff] at hmem
    rcases hmem with ⟨⟨σ₀, Sι₀⟩, hst₀, hstep⟩
    rcases ih req₀ ht₀ hst₀ with ⟨hinj₀, hcard₀⟩
    let Sρ₀ : Finset (Fin n) := Finset.univ \ Finset.univ.image σ₀
    have hSρ₀_card : Sρ₀.card = n - t := by
      have hsub : Finset.univ.image σ₀ ⊆ (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin,
        Finset.card_image_of_injective _ hinj₀, Finset.card_univ, Fintype.card_fin]
    have hSι₀_card : Sι₀.card = n - t := hcard₀.symm.trans hSρ₀_card
    have hSρ₀_ne : Sρ₀.Nonempty := Finset.card_pos.mp (by omega)
    have hSι₀_ne : Sι₀.Nonempty := Finset.card_pos.mp (by omega)
    have hsnoc_inj : ∀ {s : Fin n}, s ∈ Sρ₀ →
        Function.Injective (Fin.snoc (α := fun _ ↦ Fin n) σ₀ s) := by
      intro s hs a b hab
      have hsnot : ∀ q : Fin t, σ₀ q ≠ s := fun q heq ↦
        (Finset.mem_sdiff.mp hs).2 (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, heq⟩)
      refine Fin.lastCases ?_ (fun i ↦ ?_) a hab
      · refine Fin.lastCases ?_ (fun j ↦ ?_) b
        · intro _; rfl
        · intro heq; simp only [Fin.snoc_last, Fin.snoc_castSucc] at heq
          exact (hsnot j heq.symm).elim
      · refine Fin.lastCases ?_ (fun j ↦ ?_) b
        · intro heq; simp only [Fin.snoc_last, Fin.snoc_castSucc] at heq
          exact (hsnot i heq).elim
        · intro heq; simp only [Fin.snoc_castSucc] at heq
          exact congrArg Fin.castSucc (hinj₀ heq)
    dsimp only at hstep
    split_ifs at hstep with htrig
    · rw [PMF.mem_support_bind_iff] at hstep
      rcases hstep with ⟨s_σ, hs_σ, hμ⟩
      rw [PMF.mem_support_map_iff] at hμ
      rcases hμ with ⟨μ, hμ_supp, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      have hs_mem : s_σ ∈ Sρ₀ := mem_support_mdhAssignPMF S Z_prev req₀ ht hSρ₀_ne hs_σ
      have hσ_inj := hsnoc_inj hs_mem
      -- Show `μ` is injective via `mem_support_harmonicRun_inv` since `OPT(req) < Z_next`!
      have hopt_lt : optPrefixCost S.loc (S.loc ∘ req) ht < Z_next := lt_estimateZ _
      rcases exists_optPrefixCost_eq S.loc (S.loc ∘ req) ht with ⟨φ, hφ_eq⟩
      have hφ_comp : ∀ q : Fin (t + 1), SameComp S Z_next (req q) (φ q) := by
        intro q
        have hle : S.dist (req q) (φ q) ≤ injMatchCost S.loc (S.loc ∘ req) φ := by
          rw [ServerConfig.dist_eq_abs_sub, injMatchCost_eq_sum]
          exact Finset.single_le_sum (f := fun j ↦ |S.loc (req j) - S.loc (φ j)|)
            (fun j _ ↦ abs_nonneg _) (Finset.mem_univ q)
        exact (sameComp_iff S Z_next _ _).mpr
          (pseudoDist_ne_top_of_dist_lt S (lt_of_le_of_lt (hφ_eq ▸ hle) hopt_lt))
      have hμ_inj : Function.Injective μ :=
        (mem_support_harmonicRun_inv S Z_next req φ hφ_comp hμ_supp).1
      refine ⟨hσ_inj, ?_⟩
      have hsub1 : Finset.univ.image (Fin.snoc (α := fun _ ↦ Fin n) σ₀ s_σ) ⊆
          (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
      have hsub2 : Finset.univ.image μ ⊆ (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
      rw [Finset.card_sdiff_of_subset hsub1, Finset.card_sdiff_of_subset hsub2,
        Finset.card_image_of_injective _ hσ_inj, Finset.card_image_of_injective _ hμ_inj]
    · rw [PMF.mem_support_map_iff] at hstep
      rcases hstep with ⟨⟨s_σ, s_γ⟩, hp, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      have hnt : IsNonTriggerPoint S Z_prev req₀ ht r :=
        (isNonTriggerPoint_iff_not_trigger S Z_prev req₀ ht r).mpr htrig
      have hs_σ_supp : s_σ ∈ (mdhAssignPMF S Z_prev req₀ ht Sρ₀ Sι₀ r).support := by
        rw [← mdhCoupledNonTriggerStep_fst S Z_prev req₀ ht hcard₀ hnt, PMF.mem_support_map_iff]
        exact ⟨(s_σ, s_γ), hp, rfl⟩
      have hs_γ_supp : s_γ ∈ (harmonicStep S Z_prev Sι₀ r).support := by
        rw [← mdhCoupledNonTriggerStep_snd S Z_prev hcard₀ r, PMF.mem_support_map_iff]
        exact ⟨(s_σ, s_γ), hp, rfl⟩
      have hs_mem : s_σ ∈ Sρ₀ := mem_support_mdhAssignPMF S Z_prev req₀ ht hSρ₀_ne hs_σ_supp
      have hs_γ_mem : s_γ ∈ Sι₀ := mem_support_harmonicStep_mem S Z_prev hSι₀_ne r s_γ hs_γ_supp
      have hσ_inj := hsnoc_inj hs_mem
      refine ⟨hσ_inj, ?_⟩
      have hsub1 : Finset.univ.image (Fin.snoc (α := fun _ ↦ Fin n) σ₀ s_σ) ⊆
          (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
      rw [Finset.card_sdiff_of_subset hsub1, Finset.card_univ, Fintype.card_fin,
        Finset.card_image_of_injective _ hσ_inj, Finset.card_univ, Fintype.card_fin,
        Finset.card_erase_of_mem hs_γ_mem]
      omega

end ModifiedDoubledHarmonic

end Papers.arxiv_2310_12394
