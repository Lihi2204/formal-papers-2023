module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismaïl Baaj, "Chebyshev distances
   associated to the second members of systems of Max-product/Lukasiewicz Fuzzy relational
   equations", arXiv:2302.08554 (v1), https://arxiv.org/abs/2302.08554v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08554.Background

/-!
# Chebyshev Distance and Greatest Chebyshev Approximation for $\max$-$T$ Systems

This module formalizes Section 2.4 of Ismaïl Baaj, "Chebyshev distances associated to the
second members of systems of Max-product/Lukasiewicz Fuzzy relational equations"
(`arXiv:2302.08554v1`), covering:

1. The set $\mathcal{C}$ of consistent second members $c \in [0, 1]^n$ for a fixed matrix
   $A \in [0, 1]^{n \times m}$ and continuous triangular norm $T$.
2. The Chebyshev ($L_\infty$) distance $\Delta(A, b) = \inf_{c \in \mathcal{C}} \|b - c\|_\infty$
   associated to a second member $b \in [0, 1]^n$.
3. The variational characterization
   $\Delta(A, b) = \min\{\delta \in [0, 1] \mid \underline{b}(\delta) \le F(\overline{b}(\delta))\}$
   extending Cuninghame-Green and Cechlárová's theorem to general continuous t-norms.
4. The set $\mathcal{C}_b$ of Chebyshev approximations of $b$, the proof that
   $F(\overline{b}(\Delta))$ is the greatest Chebyshev approximation of $b$, attainment of the
   infimum $\Delta = \min_{c \in \mathcal{C}} \|b - c\|_\infty$, and the consistency criterion
   $\Delta = 0 \iff A \Box_T^{\max} x = b$ is consistent.

## Main declarations

- `consistentSecondMembers`, `zero_mem_consistentSecondMembers`,
  `consistencyOp_mem_consistentSecondMembers`: the set $\mathcal{C}$ of consistent second members.
- `chebyshevDist`, `coe_chebyshevDist`, `chebyshevDist_le_dist`, `le_chebyshevDist`: the
  Chebyshev distance $\Delta(A, b) = \inf_{c \in \mathcal{C}} \|b - c\|_\infty$.
- `feasibleShiftSet`, `isLeast_feasibleShiftSet_chebyshevDist`,
  `coe_chebyshevDist_eq_sInf_feasibleShiftSet`, `chebyshevDist_le_iff_mem_feasibleShiftSet`:
  Theorem 1 characterizing $\Delta(A, b)$ as the minimum shift $\delta \in [0, 1]$ with
  $\underline{b}(\delta) \le F(\overline{b}(\delta))$.
- `chebyshevApproxSet`, `isGreatest_chebyshevApproxSet`: the Chebyshev approximation set
  $\mathcal{C}_b$ and Corollary 1 showing $F(\overline{b}(\Delta))$ is its greatest element.
- `isLeast_dist_consistentSecondMembers`, `chebyshevDist_attained`,
  `chebyshevDist_eq_zero_iff_isConsistentMaxT`: Corollary 2 establishing attainment of $\Delta$ and
  the equivalence $\Delta = 0 \iff A \Box_T^{\max} x = b$ is consistent.

## Source correspondence

From `main.tex` (Section 2.4):

- : `consistentSecondMembers`,
  `mem_consistentSecondMembers_iff`, `zero_mem_consistentSecondMembers`,
  `consistencyOp_mem_consistentSecondMembers`.
-  / : `chebyshevDist`, `coe_chebyshevDist`,
  `chebyshevDist_le_dist`, `le_chebyshevDist`.
-  / : `feasibleShiftSet`,
  `isLeast_feasibleShiftSet_chebyshevDist`, `coe_chebyshevDist_eq_sInf_feasibleShiftSet`,
  `chebyshevDist_le_iff_mem_feasibleShiftSet`.
- : `chebyshevApproxSet`, `mem_chebyshevApproxSet_iff`.
- : `dist_consistencyOp_upperShiftVec_chebyshevDist`,
  `consistencyOp_upperShiftVec_chebyshevDist_mem`, `isGreatest_chebyshevApproxSet`.
- : `isLeast_dist_consistentSecondMembers`,
  `chebyshevDist_attained`, `chebyshevDist_eq_zero_iff_isConsistentMaxT`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_08554

open Filter Topology unitInterval

section ChebyshevDistance

/-- The set $\mathcal{C} = \{c \in [0, 1]^n \mid A \Box_T^{\max} x = c \text{ is consistent}\}$ of
all consistent second members for the matrix $A$ and t-norm $T$. -/
def consistentSecondMembers {n m : ℕ} (T : TNorm)
    (A : Matrix (Fin n) (Fin m) unitInterval) : Set (Fin n → unitInterval) :=
  {c | IsConsistentMaxT T A c}

/-- Membership criterion for `consistentSecondMembers`. -/
@[simp, grind =]
lemma mem_consistentSecondMembers_iff {n m : ℕ} (T : TNorm)
    (A : Matrix (Fin n) (Fin m) unitInterval) (c : Fin n → unitInterval) :
    c ∈ consistentSecondMembers T A ↔ IsConsistentMaxT T A c := Iff.rfl

/-- The zero vector always belongs to `consistentSecondMembers T A`, witnessed by $x = 0$. -/
lemma zero_mem_consistentSecondMembers {n m : ℕ} (T : TNorm)
    (A : Matrix (Fin n) (Fin m) unitInterval) :
    (0 : Fin n → unitInterval) ∈ consistentSecondMembers T A := by
  refine ⟨0, funext fun i ↦ ?_⟩
  simp only [maxTProd_apply, Pi.zero_apply, T.zero_right]
  exact le_antisymm (iSup_le fun _ ↦ le_rfl) (nonneg _)

/-- The set `consistentSecondMembers T A` is always nonempty. -/
lemma consistentSecondMembers_nonempty {n m : ℕ} (T : TNorm)
    (A : Matrix (Fin n) (Fin m) unitInterval) :
    (consistentSecondMembers T A).Nonempty :=
  ⟨0, zero_mem_consistentSecondMembers T A⟩

/-- For every vector $c \in [0, 1]^n$, $F(c)$ belongs to `consistentSecondMembers T A`. -/
lemma consistencyOp_mem_consistentSecondMembers {n m : ℕ} (T : TNorm)
    (A : Matrix (Fin n) (Fin m) unitInterval) (c : Fin n → unitInterval) :
    consistencyOp T A c ∈ consistentSecondMembers T A :=
  ⟨minResidProd T A c, rfl⟩

/-- Fixed-point characterization of membership in `consistentSecondMembers T A` for a continuous
t-norm $T$. -/
lemma mem_consistentSecondMembers_iff_consistencyOp_eq_self {n m : ℕ} (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    (A : Matrix (Fin n) (Fin m) unitInterval) (c : Fin n → unitInterval) :
    c ∈ consistentSecondMembers T A ↔ consistencyOp T A c = c :=
  (consistencyOp_eq_self_iff_isConsistentMaxT T hT A c).symm

private lemma dist_image_consistent_nonempty {n m : ℕ} (T : TNorm)
    (A : Matrix (Fin n) (Fin m) unitInterval) (b : Fin n → unitInterval) :
    ((fun c ↦ dist b c) '' consistentSecondMembers T A).Nonempty :=
  ⟨dist b 0, ⟨0, zero_mem_consistentSecondMembers T A, rfl⟩⟩

private lemma dist_image_consistent_bddBelow {n m : ℕ} (T : TNorm)
    (A : Matrix (Fin n) (Fin m) unitInterval) (b : Fin n → unitInterval) :
    BddBelow ((fun c ↦ dist b c) '' consistentSecondMembers T A) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨_, _, rfl⟩
  exact dist_nonneg

/-- The Chebyshev distance $\Delta(A, b) = \inf_{c \in \mathcal{C}} \|b - c\|_\infty$ associated
to the second member $b$ of the $\max$-$T$ system $A \Box_T^{\max} x = b$. -/
noncomputable def chebyshevDist {n m : ℕ} (T : TNorm)
    (A : Matrix (Fin n) (Fin m) unitInterval) (b : Fin n → unitInterval) : unitInterval :=
  ⟨sInf ((fun c ↦ dist b c) '' consistentSecondMembers T A),
    le_csInf ⟨dist b 0, ⟨0, zero_mem_consistentSecondMembers T A, rfl⟩⟩
      (by rintro _ ⟨_, _, rfl⟩; exact dist_nonneg),
    (csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact dist_nonneg⟩
      (Set.mem_image_of_mem _ (zero_mem_consistentSecondMembers T A))).trans
      (dist_vec_le_one b 0)⟩

/-- Real coercion of `chebyshevDist T A b` equals
$\inf_{c \in \mathcal{C}} \|b - c\|_\infty$. -/
@[simp, grind =]
lemma coe_chebyshevDist {n m : ℕ} (T : TNorm)
    (A : Matrix (Fin n) (Fin m) unitInterval) (b : Fin n → unitInterval) :
    (chebyshevDist T A b : ℝ) = sInf ((fun c ↦ dist b c) '' consistentSecondMembers T A) := rfl

/-- For every consistent second member $c \in \mathcal{C}$, $\Delta(A, b) \le \|b - c\|_\infty$. -/
lemma chebyshevDist_le_dist {n m : ℕ} (T : TNorm)
    (A : Matrix (Fin n) (Fin m) unitInterval) (b : Fin n → unitInterval)
    {c : Fin n → unitInterval} (hc : c ∈ consistentSecondMembers T A) :
    (chebyshevDist T A b : ℝ) ≤ dist b c :=
  csInf_le (dist_image_consistent_bddBelow T A b) ⟨c, hc, rfl⟩

/-- Any lower bound on $\|b - c\|_\infty$ across all $c \in \mathcal{C}$ is bounded above by
$\Delta(A, b)$. -/
lemma le_chebyshevDist {n m : ℕ} (T : TNorm)
    (A : Matrix (Fin n) (Fin m) unitInterval) (b : Fin n → unitInterval)
    {r : ℝ} (hr : ∀ c ∈ consistentSecondMembers T A, r ≤ dist b c) :
    r ≤ (chebyshevDist T A b : ℝ) := by
  refine le_csInf (dist_image_consistent_nonempty T A b) ?_
  rintro _ ⟨c, hc, rfl⟩
  exact hr c hc

/-- The feasible shift set
$\{\delta \in [0, 1] \mid \underline{b}(\delta) \le F(\overline{b}(\delta))\}$
appearing in the variational characterization of $\Delta(A, b)$. -/
def feasibleShiftSet {n m : ℕ} (T : TNorm) (A : Matrix (Fin n) (Fin m) unitInterval)
    (b : Fin n → unitInterval) : Set unitInterval :=
  {δ : unitInterval | lowerShiftVec b δ ≤ consistencyOp T A (upperShiftVec b δ)}

/-- Membership criterion for `feasibleShiftSet`. -/
@[simp, grind =]
lemma mem_feasibleShiftSet_iff {n m : ℕ} (T : TNorm) (A : Matrix (Fin n) (Fin m) unitInterval)
    (b : Fin n → unitInterval) (δ : unitInterval) :
    δ ∈ feasibleShiftSet T A b ↔ lowerShiftVec b δ ≤ consistencyOp T A (upperShiftVec b δ) :=
  Iff.rfl

/-- $\delta = 1$ always belongs to `feasibleShiftSet T A b` since $\underline{b}(1) = 0$. -/
lemma one_mem_feasibleShiftSet {n m : ℕ} (T : TNorm) (A : Matrix (Fin n) (Fin m) unitInterval)
    (b : Fin n → unitInterval) :
    (1 : unitInterval) ∈ feasibleShiftSet T A b := by
  intro i
  simp only [lowerShiftVec_one, Pi.zero_apply, nonneg']

private lemma feasibleShiftSet_val_nonempty {n m : ℕ} (T : TNorm)
    (A : Matrix (Fin n) (Fin m) unitInterval) (b : Fin n → unitInterval) :
    (Subtype.val '' feasibleShiftSet T A b).Nonempty :=
  ⟨1, ⟨1, one_mem_feasibleShiftSet T A b, rfl⟩⟩

private lemma feasibleShiftSet_val_bddBelow {n m : ℕ} (T : TNorm)
    (A : Matrix (Fin n) (Fin m) unitInterval) (b : Fin n → unitInterval) :
    BddBelow (Subtype.val '' feasibleShiftSet T A b) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨δ, _, rfl⟩
  exact δ.2.1

private noncomputable def feasibleShiftInf {n m : ℕ} (T : TNorm)
    (A : Matrix (Fin n) (Fin m) unitInterval) (b : Fin n → unitInterval) : unitInterval :=
  ⟨sInf (Subtype.val '' feasibleShiftSet T A b),
    le_csInf (feasibleShiftSet_val_nonempty T A b) (by rintro _ ⟨δ, _, rfl⟩; exact δ.2.1),
    csInf_le (feasibleShiftSet_val_bddBelow T A b) ⟨1, one_mem_feasibleShiftSet T A b, rfl⟩⟩

private lemma isLeast_feasibleShiftInf {n m : ℕ} (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    (A : Matrix (Fin n) (Fin m) unitInterval) (b : Fin n → unitInterval) :
    IsLeast (feasibleShiftSet T A b) (feasibleShiftInf T A b) := by
  set Δ' := feasibleShiftInf T A b
  have hlower : ∀ δ ∈ feasibleShiftSet T A b, Δ' ≤ δ := fun δ hδ ↦
    Subtype.coe_le_coe.mp (csInf_le (feasibleShiftSet_val_bddBelow T A b) ⟨δ, hδ, rfl⟩)
  refine ⟨?_, hlower⟩
  have hex : ∀ k : ℕ, ∃ δ ∈ feasibleShiftSet T A b,
      (δ : ℝ) < (Δ' : ℝ) + 1 / ((k : ℝ) + 1) := by
    intro k
    have hlt : sInf (Subtype.val '' feasibleShiftSet T A b) < (Δ' : ℝ) + 1 / ((k : ℝ) + 1) := by
      change (Δ' : ℝ) < (Δ' : ℝ) + 1 / ((k : ℝ) + 1)
      linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    rcases (csInf_lt_iff (feasibleShiftSet_val_bddBelow T A b)
      (feasibleShiftSet_val_nonempty T A b)).mp hlt with ⟨r, ⟨δ, hδ, rfl⟩, hr⟩
    exact ⟨δ, hδ, hr⟩
  choose δ hδ_mem hδ_lt using hex
  have hδ_ge : ∀ k, Δ' ≤ δ k := fun k ↦ hlower (δ k) (hδ_mem k)
  have hlim_coe : Tendsto (fun k ↦ (δ k : ℝ)) atTop (nhds (Δ' : ℝ)) := by
    have h0 : Tendsto (fun k : ℕ ↦ (Δ' : ℝ) + 1 / ((k : ℝ) + 1)) atTop (nhds ((Δ' : ℝ) + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun k ↦ Subtype.coe_le_coe.mpr (hδ_ge k)) (fun k ↦ (hδ_lt k).le)
  have hlim : Tendsto δ atTop (nhds Δ') := tendsto_subtype_rng.mpr hlim_coe
  have hlim_low : Tendsto (fun k ↦ lowerShiftVec b (δ k)) atTop (nhds (lowerShiftVec b Δ')) :=
    ((continuous_lowerShiftVec b).tendsto Δ').comp hlim
  have hlim_up : Tendsto (fun k ↦ upperShiftVec b (δ k)) atTop (nhds (upperShiftVec b Δ')) :=
    ((continuous_upperShiftVec b).tendsto Δ').comp hlim
  have hlim_F : Tendsto (fun k ↦ consistencyOp T A (upperShiftVec b (δ k)))
      atTop (nhds (consistencyOp T A (upperShiftVec b Δ'))) :=
    consistencyOp_rightContinuous T hT A (upperShiftVec b Δ')
      (fun k ↦ upperShiftVec b (δ k))
      (fun k ↦ upperShiftVec_mono_right b (hδ_ge k)) hlim_up
  intro i
  exact le_of_tendsto_of_tendsto
    ((tendsto_pi_nhds.mp hlim_low) i) ((tendsto_pi_nhds.mp hlim_F) i)
    (Eventually.of_forall fun k ↦ hδ_mem k i)

/-- **Theorem 1**: For any continuous t-norm $T$,
matrix $A \in [0, 1]^{n \times m}$, and vector $b \in [0, 1]^n$, the Chebyshev distance
$\Delta(A, b)$ is the least element of
$\{\delta \in [0, 1] \mid \underline{b}(\delta) \le F(\overline{b}(\delta))\}$. -/
theorem isLeast_feasibleShiftSet_chebyshevDist {n m : ℕ} (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    (A : Matrix (Fin n) (Fin m) unitInterval) (b : Fin n → unitInterval) :
    IsLeast (feasibleShiftSet T A b) (chebyshevDist T A b) := by
  have hΔ' := isLeast_feasibleShiftInf T hT A b
  suffices h_eq : chebyshevDist T A b = feasibleShiftInf T A b by rwa [h_eq]
  apply le_antisymm
  · rw [← Subtype.coe_le_coe]
    have h1 : lowerShiftVec b (feasibleShiftInf T A b) ≤
        consistencyOp T A (upperShiftVec b (feasibleShiftInf T A b)) := hΔ'.1
    have h2 : consistencyOp T A (upperShiftVec b (feasibleShiftInf T A b)) ≤
        upperShiftVec b (feasibleShiftInf T A b) :=
      consistencyOp_le T hT A _
    have hdist : dist b (consistencyOp T A (upperShiftVec b (feasibleShiftInf T A b))) ≤
        (feasibleShiftInf T A b : ℝ) :=
      (dist_vec_le_iff b _ _).mpr ⟨h1, h2⟩
    exact (chebyshevDist_le_dist T A b
      (consistencyOp_mem_consistentSecondMembers T A _)).trans hdist
  · rw [← Subtype.coe_le_coe]
    refine le_chebyshevDist T A b fun c hc ↦ ?_
    let δ : unitInterval := ⟨dist b c, dist_nonneg, dist_vec_le_one b c⟩
    have hbounds : lowerShiftVec b δ ≤ c ∧ c ≤ upperShiftVec b δ :=
      (dist_vec_le_iff b c δ).mp le_rfl
    have hFc : consistencyOp T A c = c :=
      (mem_consistentSecondMembers_iff_consistencyOp_eq_self T hT A c).mp hc
    have hδ_feas : δ ∈ feasibleShiftSet T A b := by
      calc
        lowerShiftVec b δ ≤ c := hbounds.1
        _ = consistencyOp T A c := hFc.symm
        _ ≤ consistencyOp T A (upperShiftVec b δ) := consistencyOp_monotone T A hbounds.2
    exact Subtype.coe_le_coe.mpr (hΔ'.2 hδ_feas)

/-- Infimum form of **Theorem 1**:
$\Delta(A, b) =
\inf\{\delta \in [0, 1] \mid \underline{b}(\delta) \le F(\overline{b}(\delta))\}$. -/
theorem coe_chebyshevDist_eq_sInf_feasibleShiftSet {n m : ℕ} (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    (A : Matrix (Fin n) (Fin m) unitInterval) (b : Fin n → unitInterval) :
    (chebyshevDist T A b : ℝ) = sInf (Subtype.val '' feasibleShiftSet T A b) := by
  have hleast := isLeast_feasibleShiftSet_chebyshevDist T hT A b
  refine le_antisymm ?_
    (csInf_le (feasibleShiftSet_val_bddBelow T A b) ⟨_, hleast.1, rfl⟩)
  refine le_csInf (feasibleShiftSet_val_nonempty T A b) ?_
  rintro _ ⟨δ, hδ, rfl⟩
  exact Subtype.coe_le_coe.mpr (hleast.2 hδ)

/-- Upward closure of `feasibleShiftSet`: for $\delta \in [0, 1]$,
$\Delta(A, b) \le \delta \iff \underline{b}(\delta) \le F(\overline{b}(\delta))$. -/
theorem chebyshevDist_le_iff_mem_feasibleShiftSet {n m : ℕ} (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    (A : Matrix (Fin n) (Fin m) unitInterval) (b : Fin n → unitInterval) (δ : unitInterval) :
    chebyshevDist T A b ≤ δ ↔ δ ∈ feasibleShiftSet T A b := by
  have hleast := isLeast_feasibleShiftSet_chebyshevDist T hT A b
  refine ⟨fun h ↦ ?_, fun h ↦ hleast.2 h⟩
  calc
    lowerShiftVec b δ ≤ lowerShiftVec b (chebyshevDist T A b) := lowerShiftVec_anti_right b h
    _ ≤ consistencyOp T A (upperShiftVec b (chebyshevDist T A b)) := hleast.1
    _ ≤ consistencyOp T A (upperShiftVec b δ) :=
        consistencyOp_monotone T A (upperShiftVec_mono_right b h)

/-- The set $\mathcal{C}_b = \{c \in \mathcal{C} \mid \|b - c\|_\infty = \Delta(A, b)\}$ of
Chebyshev approximations of the second member $b$. -/
def chebyshevApproxSet {n m : ℕ} (T : TNorm)
    (A : Matrix (Fin n) (Fin m) unitInterval) (b : Fin n → unitInterval) :
    Set (Fin n → unitInterval) :=
  {c ∈ consistentSecondMembers T A | dist b c = (chebyshevDist T A b : ℝ)}

/-- Membership criterion for `chebyshevApproxSet`. -/
@[simp, grind =]
lemma mem_chebyshevApproxSet_iff {n m : ℕ} (T : TNorm)
    (A : Matrix (Fin n) (Fin m) unitInterval) (b : Fin n → unitInterval)
    (c : Fin n → unitInterval) :
    c ∈ chebyshevApproxSet T A b ↔
      c ∈ consistentSecondMembers T A ∧ dist b c = (chebyshevDist T A b : ℝ) := Iff.rfl

/-- The Chebyshev distance between $b$ and $F(\overline{b}(\Delta))$ equals $\Delta(A, b)$. -/
theorem dist_consistencyOp_upperShiftVec_chebyshevDist {n m : ℕ} (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    (A : Matrix (Fin n) (Fin m) unitInterval) (b : Fin n → unitInterval) :
    dist b (consistencyOp T A (upperShiftVec b (chebyshevDist T A b))) =
      (chebyshevDist T A b : ℝ) := by
  have h1 : lowerShiftVec b (chebyshevDist T A b) ≤
      consistencyOp T A (upperShiftVec b (chebyshevDist T A b)) :=
    (isLeast_feasibleShiftSet_chebyshevDist T hT A b).1
  have h2 : consistencyOp T A (upperShiftVec b (chebyshevDist T A b)) ≤
      upperShiftVec b (chebyshevDist T A b) :=
    consistencyOp_le T hT A _
  refine le_antisymm ((dist_vec_le_iff b _ _).mpr ⟨h1, h2⟩) ?_
  exact chebyshevDist_le_dist T A b (consistencyOp_mem_consistentSecondMembers T A _)

/-- $F(\overline{b}(\Delta))$ belongs to the set $\mathcal{C}_b$ of Chebyshev approximations
of $b$. -/
theorem consistencyOp_upperShiftVec_chebyshevDist_mem {n m : ℕ} (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    (A : Matrix (Fin n) (Fin m) unitInterval) (b : Fin n → unitInterval) :
    consistencyOp T A (upperShiftVec b (chebyshevDist T A b)) ∈ chebyshevApproxSet T A b :=
  ⟨consistencyOp_mem_consistentSecondMembers T A _,
    dist_consistencyOp_upperShiftVec_chebyshevDist T hT A b⟩

/-- **Corollary 1**: $F(\overline{b}(\Delta)) \in \mathcal{C}_b$ is the
greatest Chebyshev approximation of the second member $b$ of the system $A \Box_T^{\max} x = b$. -/
theorem isGreatest_chebyshevApproxSet {n m : ℕ} (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    (A : Matrix (Fin n) (Fin m) unitInterval) (b : Fin n → unitInterval) :
    IsGreatest (chebyshevApproxSet T A b)
      (consistencyOp T A (upperShiftVec b (chebyshevDist T A b))) := by
  refine ⟨consistencyOp_upperShiftVec_chebyshevDist_mem T hT A b, fun c hc ↦ ?_⟩
  rcases hc with ⟨hc_cons, hc_dist⟩
  have hbounds := (dist_vec_le_iff b c (chebyshevDist T A b)).mp hc_dist.le
  have hFc : consistencyOp T A c = c :=
    (mem_consistentSecondMembers_iff_consistencyOp_eq_self T hT A c).mp hc_cons
  calc
    c = consistencyOp T A c := hFc.symm
    _ ≤ consistencyOp T A (upperShiftVec b (chebyshevDist T A b)) :=
        consistencyOp_monotone T A hbounds.2

/-- **Corollary 2 (Part 1)**: The Chebyshev distance $\Delta(A, b)$
is attained as the minimum $\min_{c \in \mathcal{C}} \|b - c\|_\infty$. -/
theorem isLeast_dist_consistentSecondMembers {n m : ℕ} (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    (A : Matrix (Fin n) (Fin m) unitInterval) (b : Fin n → unitInterval) :
    IsLeast ((fun c ↦ dist b c) '' consistentSecondMembers T A) (chebyshevDist T A b : ℝ) := by
  refine ⟨⟨consistencyOp T A (upperShiftVec b (chebyshevDist T A b)),
      consistencyOp_mem_consistentSecondMembers T A _,
      dist_consistencyOp_upperShiftVec_chebyshevDist T hT A b⟩, ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  exact chebyshevDist_le_dist T A b hc

/-- Existence of a consistent second member $c \in \mathcal{C}$ attaining
$\|b - c\|_\infty = \Delta(A, b)$. -/
theorem chebyshevDist_attained {n m : ℕ} (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    (A : Matrix (Fin n) (Fin m) unitInterval) (b : Fin n → unitInterval) :
    ∃ c ∈ consistentSecondMembers T A, dist b c = (chebyshevDist T A b : ℝ) :=
  ⟨consistencyOp T A (upperShiftVec b (chebyshevDist T A b)),
    consistencyOp_mem_consistentSecondMembers T A _,
    dist_consistencyOp_upperShiftVec_chebyshevDist T hT A b⟩

/-- **Corollary 2 (Part 2)**: $\Delta(A, b) = 0$ if and only if
the system $A \Box_T^{\max} x = b$ is consistent. -/
theorem chebyshevDist_eq_zero_iff_isConsistentMaxT {n m : ℕ} (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    (A : Matrix (Fin n) (Fin m) unitInterval) (b : Fin n → unitInterval) :
    chebyshevDist T A b = 0 ↔ IsConsistentMaxT T A b := by
  refine ⟨fun h0 ↦ ?_, fun hcons ↦ ?_⟩
  · rcases chebyshevDist_attained T hT A b with ⟨c, hc, hdist⟩
    rw [h0] at hdist
    simp only [Set.Icc.coe_zero, dist_eq_zero] at hdist
    rwa [hdist]
  · apply Subtype.ext
    simp only [Set.Icc.coe_zero]
    refine le_antisymm ?_ (chebyshevDist T A b).2.1
    simpa [dist_self] using chebyshevDist_le_dist T A b hcons

end ChebyshevDistance

end Papers.arxiv_2302_08554
