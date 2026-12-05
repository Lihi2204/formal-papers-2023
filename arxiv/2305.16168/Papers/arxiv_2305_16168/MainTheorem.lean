module

/- Source paper attribution (adapted work):
   Adapted from: Cordell Hammon, Jonathan Meddaugh, Jasmin Mohn, and Brian E. Raines,
   "Specification and $\omega$-chaos in non-compact systems", arXiv:2305.16168 (v1),
   https://arxiv.org/abs/2305.16168v1. Copyright (c) 2023 Cordell Hammon, Jonathan Meddaugh,
   Jasmin Mohn, and Brian E. Raines; licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors is implied.
-/

public import Papers.arxiv_2305_16168.OrbitBlocks
public import Papers.arxiv_2305_16168.ShiftSpace
public import Mathlib.Data.Nat.Pairing

import Mathlib.Topology.MetricSpace.Gluing

/-!
# Lindelöf Diagonalization, Limit Separation, and Dense Omega-Chaos

This module completes the formalization of Section 3 of Cordell Hammon, Jonathan Meddaugh,
Jasmin Mohn, and Brian E. Raines, *Specification and $\omega$-chaos in non-compact systems*
(`arXiv:2305.16168v1`):

1. **Lindelöf open-cover extraction on $H_\beta$** (`Papers.arxiv_2305_16168.orbitBlockNbhd`,
   `Papers.arxiv_2305_16168.exists_orbitBlockCoverSeq`):
   For each $n \in \mathbb{N}$ and $z \in H_\beta$, the open neighborhood
   $$U_{z, n} = \{y \in X : \forall i \le b_n,\; d(f^i(y), f^i(z)) < \varepsilon / 4\}$$
   covers $H_\beta$; since $H_\beta$ is closed in the Lindelöf space $X$ and nonempty, each level
   admits a countable subcover enumerated as a sequence $(\gamma_{n, k})_{k \in \mathbb{N}}$ inside
   $H_\beta$.
2. **Cantor diagonalization and specification pattern $p_\beta$**
(`Papers.arxiv_2305_16168.diagTargetSeq`,
   `Papers.arxiv_2305_16168.diagBoundSeq`, `Papers.arxiv_2305_16168.exists_diagShadowPoint`):
   Interleaving $(\gamma_{n, k})$ via `Nat.unpair` with growing initial segments
   $(s, \dots, f^m(s))$ and starting at $\xi$ produces a shadowing point
   $p_\beta \in B_{\varepsilon/8}(\xi)$ via infinite specification.
3. **Inclusion and disjointness of $\omega$-limit sets**:
   -
     `closureOmegaOrbitBlockSet_union_singleton_subset_discreteOmegaLimit`:
     $H_\beta \cup \{s\} \subseteq \omega_f(p_\beta)$.
   - `Papers.arxiv_2305_16168.disjoint_discreteOmegaLimit_omegaOrbitBlockSet`:
     if $\overline{\mathrm{Orb}_\sigma(\beta)} \cap \overline{\mathrm{Orb}_\sigma(\chi)} =
     \emptyset$, then $\omega_f(p_\chi) \cap H'_\beta = \emptyset$.
4. **Main Theorem, open-set uncountability, and concrete realizations**:
   -
     `exhibitsDenseOmegaChaos_of_isLocallyExpanding_of_hasInfiniteOrbitSpecification`
     and
     `Papers.arxiv_2305_16168.IsSurjectiveDynamicalSystem.exhibitsDenseOmegaChaos`: any locally
     distance-expanding
     continuous surjection on a Lindelöf metric space with infinite orbit specification and three
     points having strictly positively separated forward orbit closures exhibits dense
     $\omega$-chaos (strictly generalizing the paper's Main Theorem by omitting the redundant
     open-set uncountability assumption, which follows both a posteriori via
     `Papers.arxiv_2305_16168.not_countable_of_isOpen_nonempty_of_exhibitsDenseOmegaChaos` and
     directly from the Main Theorem hypotheses via
     `not_countable_of_isOpen_nonempty_of_isLocallyExpanding_of_hasInfiniteOrbitSpecification`).
   - `Papers.arxiv_2305_16168.exists_exhibitsOmegaChaos_not_exhibitsDenseOmegaChaos`:
     disjoint-union counterexample on `(ℕ → Fin 2) ⊕ Unit` with
     `Sum.elim (Sum.inl ∘ oneSidedShift (A := Fin 2)) Sum.inr` exhibiting global $\omega$-chaos
     while containing a nonempty countable open set and hence failing dense $\omega$-chaos.
   - `Papers.arxiv_2305_16168.exhibitsDenseOmegaChaos_oneSidedShift_nat`: concrete non-compact
     Lindelöf witness
     on Baire space $(\mathbb{N}^\omega, \sigma)$ equipped with
     `Papers.arxiv_2305_16168.numberShiftMetricSpace ℕ`,
     verifying all Main Theorem hypotheses simultaneously alongside `¬ CompactSpace (ℕ → ℕ)`.

## Main declarations

- `Papers.arxiv_2305_16168.orbitBlockNbhd`, `Papers.arxiv_2305_16168.isOpen_orbitBlockNbhd`,
  `Papers.arxiv_2305_16168.exists_orbitBlockCoverSeq`: open neighborhoods $U_{z, n}$ and countable
  Lindelöf
  subcover sequence on $H_\beta$.
- `Papers.arxiv_2305_16168.diagTargetSeq`, `Papers.arxiv_2305_16168.diagBoundSeq`,
  `Papers.arxiv_2305_16168.exists_diagShadowPoint`:
  Cantor-diagonalized target/duration schedules and $\varepsilon / 8$-shadowing point $p_\beta$.
- `Papers.arxiv_2305_16168.closureOmegaOrbitBlockSet_union_singleton_subset_discreteOmegaLimit`:
  inclusion $H_\beta \cup \{s\} \subseteq \omega_f(p_\beta)$.
- `Papers.arxiv_2305_16168.disjoint_discreteOmegaLimit_omegaOrbitBlockSet`: disjointness
  $\omega_f(p_\chi) \cap H'_\beta = \emptyset$ for disjoint shift orbit closures.
-
  `exhibitsDenseOmegaChaos_of_isLocallyExpanding_of_hasInfiniteOrbitSpecification`,
  `Papers.arxiv_2305_16168.IsSurjectiveDynamicalSystem.exhibitsDenseOmegaChaos`: Main Theorem
  proving dense
  $\omega$-chaos.
- `Papers.arxiv_2305_16168.not_countable_of_isOpen_nonempty_of_exhibitsDenseOmegaChaos`,
  `not_countable_of_isOpen_nonempty_of_isLocallyExpanding_of_hasInfiniteOrbitSpecification`:
  deduction of open-set uncountability from dense $\omega$-chaos and directly from the Main
  Theorem hypotheses.
- `Papers.arxiv_2305_16168.exists_exhibitsOmegaChaos_not_exhibitsDenseOmegaChaos`: disjoint-union
  witness exhibiting `ExhibitsOmegaChaos` while failing `ExhibitsDenseOmegaChaos`.
- `Papers.arxiv_2305_16168.exhibitsDenseOmegaChaos_oneSidedShift_nat`: joint intended-domain
  inhabitation on
  non-compact Baire space $(\mathbb{N}^\omega, \sigma)$.

## Source correspondence

Corresponds to `FINALDRAFT_Lindelof_Spaces_With_Infinite_Spec.tex`,
Section 1 (lines 92–94), Section 2 (lines 234–237), and Section 3 (lines 253–255, 395–534):

- Open neighborhoods $U_{z, n}$ and Lindelöf subcovers $H_{\beta, n}$ (lines 395–405):
  `Papers.arxiv_2305_16168.orbitBlockNbhd`, `Papers.arxiv_2305_16168.isOpen_orbitBlockNbhd`,
  `Papers.arxiv_2305_16168.exists_orbitBlockCoverSeq`.
- Diagonalization and specification pattern $p_\beta$ (lines 403–414):
  `Papers.arxiv_2305_16168.diagTargetSeq`, `Papers.arxiv_2305_16168.diagBoundSeq`,
  `Papers.arxiv_2305_16168.exists_diagShadowPoint`.
- Lemma (`H_\beta \cup \{s\} \subseteq \omega(p_\beta)`, lines 419–437):
  `Papers.arxiv_2305_16168.closureOmegaOrbitBlockSet_union_singleton_subset_discreteOmegaLimit`.
- Lemma (`\label{omega_p_gamma_is_disjoint_from_H_beta}`, lines 440–514):
  `Papers.arxiv_2305_16168.disjoint_discreteOmegaLimit_omegaOrbitBlockSet`.
- Main Theorem (`\label{MainThm}`, lines 92–94, 253–255, 520–532):
  `exhibitsDenseOmegaChaos_of_isLocallyExpanding_of_hasInfiniteOrbitSpecification`,
  `Papers.arxiv_2305_16168.IsSurjectiveDynamicalSystem.exhibitsDenseOmegaChaos`,
  `not_countable_of_isOpen_nonempty_of_isLocallyExpanding_of_hasInfiniteOrbitSpecification`.
- Disjoint-union example and remark on countable open sets (lines 234–237, 533):
  `Papers.arxiv_2305_16168.not_countable_of_isOpen_nonempty_of_exhibitsDenseOmegaChaos`,
  `Papers.arxiv_2305_16168.exists_exhibitsOmegaChaos_not_exhibitsDenseOmegaChaos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_16168

open PaperLib.Dynamics Dynamics Filter Function Set
open scoped Topology

/-! ### 1. Lindelöf neighborhoods `U_{z, n}` and diagonal specification schedule -/

section LindelofCover

variable {X : Type*} [PseudoMetricSpace X]

/-- Dynamic `b_n`-iterate open neighborhood
$U_{z, n} = \{y \in X : \forall i \le b_n,\; d(f^i(y), f^i(z)) < \varepsilon / 4\}$. -/
def orbitBlockNbhd (f : X → X) (ε : ℝ) (N P n : ℕ) (z : X) : Set X :=
  {y : X | ∀ i ≤ orbitBlockEnd N P n, dist (f^[i] y) (f^[i] z) < ε / 4}

/-- Definitional unfolding of `Papers.arxiv_2305_16168.orbitBlockNbhd`. -/
lemma orbitBlockNbhd_def (f : X → X) (ε : ℝ) (N P n : ℕ) (z : X) :
    orbitBlockNbhd f ε N P n z =
      {y : X | ∀ i ≤ orbitBlockEnd N P n, dist (f^[i] y) (f^[i] z) < ε / 4} := by
  rfl

/-- Membership characterization for `Papers.arxiv_2305_16168.orbitBlockNbhd`. -/
@[simp, grind =]
lemma mem_orbitBlockNbhd_iff {f : X → X} {ε : ℝ} {N P n : ℕ} {z y : X} :
    y ∈ orbitBlockNbhd f ε N P n z ↔
      ∀ i ≤ orbitBlockEnd N P n, dist (f^[i] y) (f^[i] z) < ε / 4 := by
  exact Iff.rfl

/-- Every point `z` belongs to `Papers.arxiv_2305_16168.orbitBlockNbhd f ε N P n z` when `0 < ε`.
-/
lemma mem_orbitBlockNbhd_self (f : X → X) {ε : ℝ} (hε : 0 < ε) (N P n : ℕ) (z : X) :
    z ∈ orbitBlockNbhd f ε N P n z := fun i _ ↦ by
  rw [dist_self]
  linarith

/-- Each neighborhood `Papers.arxiv_2305_16168.orbitBlockNbhd f ε N P n z` is open when `f` is
continuous. -/
theorem isOpen_orbitBlockNbhd {f : X → X} (hf : Continuous f) (ε : ℝ) (N P n : ℕ) (z : X) :
    IsOpen (orbitBlockNbhd f ε N P n z) := by
  have heq : orbitBlockNbhd f ε N P n z =
      ⋂ i ∈ Finset.range (orbitBlockEnd N P n + 1),
        (f^[i]) ⁻¹' Metric.ball (f^[i] z) (ε / 4) := by
    ext y
    simp only [mem_orbitBlockNbhd_iff, Set.mem_iInter, Finset.mem_range, Set.mem_preimage,
      Metric.mem_ball, Nat.lt_succ_iff]
  rw [heq]
  exact isOpen_biInter_finset fun i _ ↦ Metric.isOpen_ball.preimage (hf.iterate i)

/-- Using the Lindelöf property of `X`, closedness of `H_β`, and nonemptiness of `H_β`, extract a
countable cover sequence `γ : ℕ → ℕ → X` inside `H_β` such that for every `υ ∈ H_β` and `n : ℕ`,
`υ ∈ orbitBlockNbhd f ε N P n (γ n k)` for some `k : ℕ`. -/
theorem exists_orbitBlockCoverSeq [LindelofSpace X] {f : X → X} (hf : Continuous f)
    {t : Fin 2 → X} {ε : ℝ} (hε : 0 < ε) {N P : ℕ}
    (hne : ∀ α : ℕ → Fin 2, (orbitBlockSet f t ε N P α).Nonempty) (β : ℕ → Fin 2) :
    ∃ γ : ℕ → ℕ → X,
      (∀ n k : ℕ, γ n k ∈ closureOmegaOrbitBlockSet f t ε N P β) ∧
      (∀ υ ∈ closureOmegaOrbitBlockSet f t ε N P β, ∀ n : ℕ,
        ∃ k : ℕ, υ ∈ orbitBlockNbhd f ε N P n (γ n k)) := by
  let H : Set X := closureOmegaOrbitBlockSet f t ε N P β
  have hH_lind : IsLindelof H := (isClosed_closureOmegaOrbitBlockSet f t ε N P β).isLindelof
  have hH_ne : H.Nonempty := nonempty_closureOmegaOrbitBlockSet hne β
  have hlevel : ∀ n : ℕ, ∃ γn : ℕ → X,
      (∀ k : ℕ, γn k ∈ H) ∧ (∀ υ ∈ H, ∃ k : ℕ, υ ∈ orbitBlockNbhd f ε N P n (γn k)) := by
    intro n
    let U : ↥H → Set X := fun z ↦ orbitBlockNbhd f ε N P n z.1
    have hU_open : ∀ z : ↥H, IsOpen (U z) := fun z ↦ isOpen_orbitBlockNbhd hf ε N P n z.1
    have hcov : H ⊆ ⋃ z : ↥H, U z := fun υ hυ ↦
      Set.mem_iUnion.mpr ⟨⟨υ, hυ⟩, mem_orbitBlockNbhd_self f hε N P n υ⟩
    obtain ⟨T, hT_cnt, hT_cov⟩ := isLindelof_iff_countable_subcover.mp hH_lind U hU_open hcov
    let S : Set X := Subtype.val '' T
    have hS_cnt : S.Countable := hT_cnt.image Subtype.val
    have hS_ne : S.Nonempty := by
      obtain ⟨υ₀, hυ₀⟩ := hH_ne
      obtain ⟨z, hzT, hmem⟩ := Set.mem_iUnion₂.mp (hT_cov hυ₀)
      exact ⟨z.1, z, hzT, rfl⟩
    obtain ⟨γn, hγn_range⟩ := hS_cnt.exists_eq_range hS_ne
    refine ⟨γn, fun k ↦ ?_, fun υ hυ ↦ ?_⟩
    · have hkS : γn k ∈ S := hγn_range ▸ Set.mem_range_self k
      rcases hkS with ⟨z, _, hz⟩
      exact hz ▸ z.2
    · obtain ⟨z, hzT, hmem⟩ := Set.mem_iUnion₂.mp (hT_cov hυ)
      have hzS : z.1 ∈ S := ⟨z, hzT, rfl⟩
      rw [hγn_range] at hzS
      obtain ⟨k, hk⟩ := hzS
      exact ⟨k, hk ▸ hmem⟩
  choose γ hγ_mem hγ_cov using hlevel
  exact ⟨γ, hγ_mem, fun υ hυ n ↦ hγ_cov n υ hυ⟩

end LindelofCover

section DiagSchedule

/-- Interleaved target sequence `diagTargetSeq ξ s γ : ℕ → X` for the diagonal specification
pattern: block `0` is `ξ`, odd block `2 * m + 1` is `γ n k` where `(n, k) = Nat.unpair m`, and
even block `2 * m + 2` is `s`. -/
def diagTargetSeq {α : Type*} (ξ s : α) (γ : ℕ → ℕ → α) : ℕ → α
  | 0 => ξ
  | r + 1 =>
    if r % 2 = 0 then
      let p := Nat.unpair (r / 2)
      γ p.1 p.2
    else
      s

/-- Block duration sequence `diagBoundSeq N P : ℕ → ℕ` paired with
`Papers.arxiv_2305_16168.diagTargetSeq`:
block `0` has duration `0` (`ξ`), odd block `2 * m + 1` has duration `b_n = orbitBlockEnd N P n`
for `n = (Nat.unpair m).1`, and even block `2 * m + 2` has duration `m` (`s, ..., f^m(s)`). -/
def diagBoundSeq (N P : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 =>
    if r % 2 = 0 then
      orbitBlockEnd N P (Nat.unpair (r / 2)).1
    else
      r / 2

/-- Value of `Papers.arxiv_2305_16168.diagTargetSeq` on block `0`. -/
@[simp, grind =]
lemma diagTargetSeq_zero {α : Type*} (ξ s : α) (γ : ℕ → ℕ → α) :
    diagTargetSeq ξ s γ 0 = ξ := by
  rfl

/-- Value of `Papers.arxiv_2305_16168.diagTargetSeq` on odd block `2 * m + 1`. -/
@[simp, grind =]
lemma diagTargetSeq_two_mul_add_one {α : Type*} (ξ s : α) (γ : ℕ → ℕ → α) (m : ℕ) :
    diagTargetSeq ξ s γ (2 * m + 1) = γ (Nat.unpair m).1 (Nat.unpair m).2 := by
  dsimp only [diagTargetSeq]
  have hmod : (2 * m) % 2 = 0 := by omega
  have hdiv : (2 * m) / 2 = m := by omega
  rw [ite_eq_left hmod, hdiv]

/-- Value of `Papers.arxiv_2305_16168.diagTargetSeq` on `2 * Nat.pair n k + 1`. -/
lemma diagTargetSeq_pair {α : Type*} (ξ s : α) (γ : ℕ → ℕ → α) (n k : ℕ) :
    diagTargetSeq ξ s γ (2 * Nat.pair n k + 1) = γ n k := by
  rw [diagTargetSeq_two_mul_add_one, Nat.unpair_pair]

/-- Value of `Papers.arxiv_2305_16168.diagTargetSeq` on even block `2 * m + 2`. -/
@[simp, grind =]
lemma diagTargetSeq_two_mul_add_two {α : Type*} (ξ s : α) (γ : ℕ → ℕ → α) (m : ℕ) :
    diagTargetSeq ξ s γ (2 * m + 2) = s := by
  dsimp only [diagTargetSeq]
  have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
  rw [ite_eq_right hmod]

/-- Value of `Papers.arxiv_2305_16168.diagBoundSeq` on block `0`. -/
@[simp, grind =]
lemma diagBoundSeq_zero (N P : ℕ) : diagBoundSeq N P 0 = 0 := by
  rfl

/-- Value of `Papers.arxiv_2305_16168.diagBoundSeq` on odd block `2 * m + 1`. -/
@[simp, grind =]
lemma diagBoundSeq_two_mul_add_one (N P m : ℕ) :
    diagBoundSeq N P (2 * m + 1) = orbitBlockEnd N P (Nat.unpair m).1 := by
  dsimp only [diagBoundSeq]
  have hmod : (2 * m) % 2 = 0 := by omega
  have hdiv : (2 * m) / 2 = m := by omega
  rw [ite_eq_left hmod, hdiv]

/-- Value of `Papers.arxiv_2305_16168.diagBoundSeq` on `2 * Nat.pair n k + 1`. -/
lemma diagBoundSeq_pair (N P n k : ℕ) :
    diagBoundSeq N P (2 * Nat.pair n k + 1) = orbitBlockEnd N P n := by
  rw [diagBoundSeq_two_mul_add_one, Nat.unpair_pair]

/-- Value of `Papers.arxiv_2305_16168.diagBoundSeq` on even block `2 * m + 2`. -/
@[simp, grind =]
lemma diagBoundSeq_two_mul_add_two (N P m : ℕ) :
    diagBoundSeq N P (2 * m + 2) = m := by
  dsimp only [diagBoundSeq]
  have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  rw [ite_eq_right hmod, hdiv]

/-- Existence of an `ε / 8`-shadowing point `p_β` for the interleaved diagonal schedule
`(diagTargetSeq ξ s γ, diagBoundSeq N P)` from a gap witness `M > 0` for `ε / 8`. -/
theorem exists_diagShadowPoint {X : Type*} [PseudoMetricSpace X] {f : X → X}
    (hsurj : Function.Surjective f) {ε : ℝ} {M : ℕ}
    (hM_spec : ∀ (x : ℕ → X) (a b : ℕ → ℕ), (∀ i : ℕ, a i ≤ b i) →
      (∀ i : ℕ, b i < a (i + 1) ∧ b i + M ≤ a (i + 1)) →
      ∃ p : X, ∀ (i j : ℕ), a i ≤ j → j ≤ b i → dist (f^[j] p) (f^[j] (x i)) < ε / 8)
    (ξ s : X) (γ : ℕ → ℕ → X) (N P : ℕ) :
    ∃ p : X,
      dist p ξ < ε / 8 ∧
      (∀ n k j : ℕ, j ≤ orbitBlockEnd N P n →
        dist (f^[specBlockStart (diagBoundSeq N P) M (2 * Nat.pair n k + 1) + j] p)
          (f^[j] (γ n k)) < ε / 8) ∧
      (∀ m j : ℕ, j ≤ m →
        dist (f^[specBlockStart (diagBoundSeq N P) M (2 * m + 2) + j] p)
          (f^[j] s) < ε / 8) ∧
      (∀ r j : ℕ, j ≤ diagBoundSeq N P r →
        dist (f^[specBlockStart (diagBoundSeq N P) M r + j] p)
          (f^[j] (diagTargetSeq ξ s γ r)) < ε / 8) := by
  obtain ⟨p, hp⟩ := shadow_pattern_of_infiniteOrbitSpec hsurj hM_spec
    (diagTargetSeq ξ s γ) (diagBoundSeq N P) M le_rfl
  refine ⟨p, ?_, ?_, ?_, hp⟩
  · have h0 := hp 0 0 le_rfl
    simpa only [specBlockStart_zero, add_zero, Function.iterate_zero, id_eq, diagTargetSeq_zero]
      using h0
  · intro n k j hj
    have hstep := hp (2 * Nat.pair n k + 1) j (by simpa only [diagBoundSeq_pair] using hj)
    simpa only [diagTargetSeq_pair] using hstep
  · intro m j hj
    have hstep := hp (2 * m + 2) j (by simpa only [diagBoundSeq_two_mul_add_two] using hj)
    simpa only [diagTargetSeq_two_mul_add_two] using hstep

end DiagSchedule

/-! ### 2. Inclusion `H_β ∪ {s} ⊆ ω_f(p_β)` (Lemma 17) -/

section LimitInclusion

/-- If `p_β` `(ε / 8)`-shadows the interleaved diagonal schedule for `γ` covering `H_β` under
`orbitBlockNbhd f ε N P`, and `f` is locally expanding with `(η, lam)` satisfying `2 * ε < η`
and `0 < P + N`, then `H_β ∪ {s} ⊆ discreteOmegaLimit f p_β`. -/
theorem closureOmegaOrbitBlockSet_union_singleton_subset_discreteOmegaLimit
    {X : Type*} [MetricSpace X] {f : X → X} {η lam : ℝ}
    (hexp : IsLocallyExpandingWith f η lam) {t : Fin 2 → X} {ε : ℝ} (hη : 2 * ε < η)
    {N P M : ℕ} (hPN : 0 < P + N) {β : ℕ → Fin 2} {s : X} {γ : ℕ → ℕ → X}
    (hγ_cov : ∀ υ ∈ closureOmegaOrbitBlockSet f t ε N P β, ∀ n : ℕ,
      ∃ k : ℕ, υ ∈ orbitBlockNbhd f ε N P n (γ n k))
    {p : X}
    (hp_γ : ∀ n k j : ℕ, j ≤ orbitBlockEnd N P n →
      dist (f^[specBlockStart (diagBoundSeq N P) M (2 * Nat.pair n k + 1) + j] p)
        (f^[j] (γ n k)) < ε / 8)
    (hp_s : ∀ m j : ℕ, j ≤ m →
      dist (f^[specBlockStart (diagBoundSeq N P) M (2 * m + 2) + j] p) (f^[j] s) < ε / 8) :
    closureOmegaOrbitBlockSet f t ε N P β ∪ {s} ⊆ discreteOmegaLimit f p := by
  let c := diagBoundSeq N P
  have hε_nn : 0 ≤ ε := by
    have := hp_s 0 0 le_rfl
    have := dist_nonneg (x := f^[specBlockStart c M 2 + 0] p) (y := f^[0] s)
    linarith
  have hs_mem : s ∈ discreteOmegaLimit f p := by
    let idx : ℕ → ℕ := fun m ↦ specBlockStart c M (2 * m + 2)
    have hidx_tend : Tendsto idx atTop atTop :=
      tendsto_atTop_mono (fun m ↦ le_trans (by omega : m ≤ 2 * m + 2)
        ((specBlockStart_strictMono c M).id_le (2 * m + 2))) tendsto_id
    have hlim : Tendsto (fun m ↦ f^[idx m] p) atTop (𝓝 s) := by
      refine tendsto_of_isLocallyExpandingWith' hexp (j := id) (fun m j hj ↦ ?_) tendsto_id
      rw [← Function.iterate_add_apply, add_comm j (idx m)]
      exact (hp_s m j hj).trans (by linarith)
    exact mem_discreteOmegaLimit_of_tendsto hidx_tend hlim
  rintro υ (hυH | hυs)
  · choose l hl using hγ_cov υ hυH
    let idx : ℕ → ℕ := fun n ↦ specBlockStart c M (2 * Nat.pair n (l n) + 1)
    have hidx_tend : Tendsto idx atTop atTop := by
      refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_id
      have hpair : n ≤ Nat.pair n (l n) := Nat.left_le_pair n (l n)
      exact le_trans (by omega : n ≤ 2 * Nat.pair n (l n) + 1)
        ((specBlockStart_strictMono c M).id_le _)
    have hlim : Tendsto (fun n ↦ f^[idx n] p) atTop (𝓝 υ) := by
      refine tendsto_of_isLocallyExpandingWith' hexp (j := orbitBlockEnd N P)
        (fun n j hj ↦ ?_) (tendsto_orbitBlockEnd_atTop hPN)
      rw [← Function.iterate_add_apply, add_comm j (idx n)]
      have h1 := hp_γ n (l n) j hj
      have h2 := mem_orbitBlockNbhd_iff.mp (hl n) j hj
      calc dist (f^[idx n + j] p) (f^[j] υ)
          ≤ dist (f^[idx n + j] p) (f^[j] (γ n (l n))) +
              dist (f^[j] (γ n (l n))) (f^[j] υ) := dist_triangle _ _ _
        _ < ε / 8 + ε / 4 := by rw [dist_comm (f^[j] (γ n (l n))) (f^[j] υ)]; exact add_lt_add h1 h2
        _ < η := by linarith
    exact mem_discreteOmegaLimit_of_tendsto hidx_tend hlim
  · rw [Set.mem_singleton_iff.mp hυs]
    exact hs_mem

end LimitInclusion

/-! ### 3. Disjointness `ω_f(p_χ) ∩ H'_β = ∅` (Lemma 18) -/

section LimitDisjointness

private lemma exists_frequently_of_forall_ge {P₁ P₂ P₃ P₄ : ℕ → Prop}
    (h : ∀ r : ℕ, 1 ≤ r → P₁ r ∨ P₂ r ∨ P₃ r ∨ P₄ r) :
    (∃ᶠ r in atTop, P₁ r) ∨ (∃ᶠ r in atTop, P₂ r) ∨
      (∃ᶠ r in atTop, P₃ r) ∨ (∃ᶠ r in atTop, P₄ r) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨h1, h2, h3, h4⟩ := hnot
  obtain ⟨r, hr1, hr2, hr3, hr4, hr_ge⟩ :=
    (h1.and (h2.and (h3.and (h4.and (eventually_ge_atTop 1))))).exists
  rcases h r hr_ge with p1 | p2 | p3 | p4
  · exact hr1 p1
  · exact hr2 p2
  · exact hr3 p3
  · exact hr4 p4

private lemma exists_frequently_eq_of_le {g : ℕ → ℕ} {B : ℕ} (hB : ∀ r : ℕ, g r ≤ B) :
    ∃ c ≤ B, ∃ᶠ r in atTop, g r = c := by
  by_contra hnot
  push Not at hnot
  have hev : ∀ c ≤ B, ∃ K : ℕ, ∀ r ≥ K, g r ≠ c := fun c hc ↦
    eventually_atTop.mp (hnot c hc)
  choose K hK using hev
  let K₀ : ℕ := (Finset.range (B + 1)).sup fun c ↦ if hc : c ≤ B then K c hc else 0
  have hg_le : g K₀ ≤ B := hB K₀
  have hmem : g K₀ ∈ Finset.range (B + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hg_le)
  have hsup : (if hc : g K₀ ≤ B then K (g K₀) hc else 0) ≤ K₀ :=
    Finset.le_sup (f := fun c ↦ if hc : c ≤ B then K c hc else 0) hmem
  rw [dite_eq_left hg_le] at hsup
  exact hK (g K₀) hg_le K₀ hsup rfl

private lemma exists_subseq_const_or_tendsto (g : ℕ → ℕ) :
    (∃ c : ℕ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ r : ℕ, g (φ r) = c) ∨
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun r ↦ g (φ r)) atTop atTop) := by
  classical
  by_cases hbdd : ∃ B : ℕ, ∀ r : ℕ, g r ≤ B
  · obtain ⟨B, hB⟩ := hbdd
    obtain ⟨c, _, hfreq⟩ := exists_frequently_eq_of_le hB
    obtain ⟨φ, hφ, hval⟩ := Filter.extraction_of_frequently_atTop hfreq
    exact Or.inl ⟨c, φ, hφ, hval⟩
  · push Not at hbdd
    have hstep : ∀ B K : ℕ, ∃ r : ℕ, K ≤ r ∧ B ≤ g r := by
      intro B K
      let M : ℕ := max B ((Finset.range K).sup g)
      obtain ⟨r, hr⟩ := hbdd M
      refine ⟨r, ?_, le_trans (le_max_left _ _) hr.le⟩
      by_contra! hr_lt
      have hsup : g r ≤ (Finset.range K).sup g := Finset.le_sup (Finset.mem_range.mpr hr_lt)
      have : g r ≤ M := le_trans hsup (le_max_right _ _)
      omega
    right
    let step : ℕ → ℕ → ℕ := fun r prev ↦ Classical.choose (hstep (r + 1) (prev + 1))
    let φ : ℕ → ℕ := Nat.rec 0 step
    have hφ_succ : ∀ r : ℕ, φ r + 1 ≤ φ (r + 1) ∧ r + 1 ≤ g (φ (r + 1)) := fun r ↦
      Classical.choose_spec (hstep (r + 1) (φ r + 1))
    refine ⟨φ, strictMono_nat_of_lt_succ fun r ↦ (hφ_succ r).1, ?_⟩
    refine tendsto_atTop_mono (fun r ↦ ?_) tendsto_id
    cases r with
    | zero => exact Nat.zero_le _
    | succ r => exact Nat.le_of_lt_succ (Nat.lt_succ_of_le (hφ_succ r).2)

private lemma false_of_iterate_eq_of_mem_orbitBlockSet {X : Type*} [PseudoMetricSpace X]
    {f : X → X} {t : Fin 2 → X} {s : X} {ε : ℝ} {N P : ℕ} (hPN : 0 < P + N)
    (ht₀s : 2 * ε < setDist (forwardOrbit f (t 0)) (forwardOrbit f s))
    (ht₁s : 2 * ε < setDist (forwardOrbit f (t 1)) (forwardOrbit f s))
    {α' : ℕ → Fin 2} {q' : X} (hq' : q' ∈ orbitBlockSet f t ε N P α')
    {w : ℕ} (hw : f^[w] q' = s) : False := by
  have hw_le : w ≤ orbitBlockStart N P w := id_le_orbitBlockStart hPN w
  let g : ℕ := orbitBlockStart N P w - w
  have hg : g + w = orbitBlockStart N P w := Nat.sub_add_cancel hw_le
  have hmem : orbitBlockStart N P w ∈
      Set.Icc (orbitBlockStart N P w) (orbitBlockEnd N P w) :=
    ⟨le_rfl, orbitBlockStart_le_orbitBlockEnd N P w⟩
  have hstep := mem_orbitBlockSet_iff.mp hq' w (orbitBlockStart N P w) hmem
  simp only [Nat.sub_self, Function.iterate_zero, id_eq] at hstep
  rw [← hg, Function.iterate_add_apply, hw] at hstep
  have hsep : 2 * ε < setDist (forwardOrbit f (t (α' w))) (forwardOrbit f s) := by
    by_cases h0 : α' w = 0
    · rw [h0]; exact ht₀s
    · have h1 : α' w = 1 := by omega
      rw [h1]; exact ht₁s
  have hsd : setDist (forwardOrbit f (t (α' w))) (forwardOrbit f s) ≤
      dist (t (α' w)) (f^[g] s) :=
    setDist_le_dist (iterate_mem_forwardOrbit f _ 0) (iterate_mem_forwardOrbit f s g)
  rw [dist_comm] at hsd
  have hε_nn : 0 ≤ ε := by linarith [dist_nonneg (x := f^[g] s) (y := t (α' w))]
  linarith

private lemma tendsto_s_of_specBlockStart_add {X : Type*} [MetricSpace X] {f : X → X}
    {η lam ε : ℝ} (hexp : IsLocallyExpandingWith f η lam) (hη : 2 * ε < η)
    {N P M : ℕ} {p ξ s : X} {γ : ℕ → ℕ → X}
    (hp : ∀ r j : ℕ, j ≤ diagBoundSeq N P r →
      dist (f^[specBlockStart (diagBoundSeq N P) M r + j] p)
        (f^[j] (diagTargetSeq ξ s γ r)) < ε / 8)
    {k : ℕ → ℕ} (hk_mono : StrictMono k) {m : ℕ → ℕ} {w : ℕ}
    (heq : ∀ r : ℕ, k r + w = specBlockStart (diagBoundSeq N P) M (2 * m r + 2)) :
    Tendsto (fun r ↦ f^[w] (f^[k r] p)) atTop (𝓝 s) := by
  let c := diagBoundSeq N P
  have hm_tend : Tendsto m atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    obtain ⟨r₀, hr₀⟩ := (hk_mono.tendsto_atTop.eventually_ge_atTop
      (specBlockStart c M (2 * B + 2))).exists
    refine ⟨r₀, fun r hr ↦ ?_⟩
    have hk_le : k r₀ ≤ k r := hk_mono.monotone hr
    have heqr := heq r
    have hlt : specBlockStart c M (2 * B + 2) < specBlockStart c M (2 * m r + 2 + 1) := by
      have hsucc : specBlockStart c M (2 * m r + 2) < specBlockStart c M (2 * m r + 2 + 1) :=
        (specBlockStart_strictMono c M) (Nat.lt_succ_self _)
      change specBlockStart c M (2 * B + 2) ≤ k r₀ at hr₀
      change k r + w = specBlockStart c M (2 * m r + 2) at heqr
      omega
    have hidx_lt : 2 * B + 2 < 2 * m r + 2 + 1 := (specBlockStart_strictMono c M).lt_iff_lt.mp hlt
    omega
  refine tendsto_of_isLocallyExpandingWith' hexp (j := m) (fun r j hj ↦ ?_) hm_tend
  have hstep := hp (2 * m r + 2) j (by simpa only [diagBoundSeq_two_mul_add_two] using hj)
  rw [diagTargetSeq_two_mul_add_two] at hstep
  have hidx : specBlockStart c M (2 * m r + 2) + j = j + (w + k r) := by
    have := heq r
    change k r + w = specBlockStart c M (2 * m r + 2) at this
    omega
  change dist (f^[specBlockStart c M (2 * m r + 2) + j] p) (f^[j] s) < ε / 8 at hstep
  rw [hidx, Function.iterate_add_apply, Function.iterate_add_apply] at hstep
  have hε_nn : 0 ≤ ε := by
    have := dist_nonneg (x := f^[j] (f^[w] (f^[k r] p))) (y := f^[j] s)
    linarith
  exact hstep.trans (by linarith)

private lemma tendsto_of_dist_lt_mul_zpow_neg {X : Type*} [MetricSpace X] {η lam : ℝ}
    (hlam : 1 < lam) {a seq : ℕ → X} {y : X} {b : ℕ → ℕ}
    (ha : Tendsto a atTop (𝓝 y)) (hb : Tendsto b atTop atTop)
    (hdist : ∀ idx : ℕ, dist (a idx) (seq idx) < η * lam ^ (-(b idx : ℤ))) :
    Tendsto seq atTop (𝓝 y) := by
  have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam
  have hpow : Tendsto (fun d : ℕ ↦ (1 / lam) ^ d) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos zero_lt_one hlam_pos).le
      ((div_lt_one hlam_pos).mpr hlam)
  have hpow_lim : Tendsto (fun idx : ℕ ↦ η * (1 / lam) ^ b idx) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using (hpow.comp hb).const_mul η
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (g := fun idx ↦
      η * (1 / lam) ^ b idx + dist (a idx) y) (fun _ ↦ dist_nonneg) (fun idx ↦ ?_) ?_)
  · calc dist (seq idx) y
        ≤ dist (seq idx) (a idx) + dist (a idx) y := dist_triangle _ _ _
      _ ≤ η * (1 / lam) ^ b idx + dist (a idx) y := by
          rw [dist_comm (seq idx) (a idx)]
          have hpow_eq : η * lam ^ (-(b idx : ℤ)) = η * (1 / lam) ^ b idx := by
            rw [zpow_neg, zpow_natCast, one_div, inv_pow]
          exact add_le_add (hpow_eq ▸ (hdist idx).le) le_rfl
  · simpa only [add_zero] using hpow_lim.add (tendsto_iff_dist_tendsto_zero.mp ha)

private lemma disjoint_case_gamma_block {X : Type*} [MetricSpace X] {f : X → X}
    (hf : Continuous f) {η lam : ℝ} (hexp : IsLocallyExpandingWith f η lam) {t : Fin 2 → X}
    {s : X} {ε : ℝ} (hε : 0 < ε) (hη : 2 * ε < η)
    (ht₀₁ : 2 * ε < setDist (forwardOrbit f (t 0)) (forwardOrbit f (t 1)))
    (ht₀s : 2 * ε < setDist (forwardOrbit f (t 0)) (forwardOrbit f s))
    (ht₁s : 2 * ε < setDist (forwardOrbit f (t 1)) (forwardOrbit f s))
    {N P M : ℕ} (hN : 0 < N) (hNP : N < P) {χ : ℕ → Fin 2}
    {ξ : X} {γ : ℕ → ℕ → X}
    (hγ_mem : ∀ n k : ℕ, γ n k ∈ closureOmegaOrbitBlockSet f t ε N P χ) {p q' : X}
    (hp : ∀ r j : ℕ, j ≤ diagBoundSeq N P r →
      dist (f^[specBlockStart (diagBoundSeq N P) M r + j] p)
        (f^[j] (diagTargetSeq ξ s γ r)) < ε / 8)
    {α' : ℕ → Fin 2} (hq'_E : q' ∈ orbitBlockSet f t ε N P α')
    (hα'_not : α' ∉ forwardOrbitClosure (oneSidedShift (A := Fin 2)) χ)
    {k : ℕ → ℕ} (hk_mono : StrictMono k) (hlim : Tendsto (fun n ↦ f^[k n] p) atTop (𝓝 q'))
    (hfreq : ∃ᶠ r in atTop, ∃ m : ℕ,
      specBlockStart (diagBoundSeq N P) M (2 * m + 1) ≤ k r ∧
        k r ≤ specBlockStart (diagBoundSeq N P) M (2 * m + 1) +
          diagBoundSeq N P (2 * m + 1)) : False := by
  have hPN : 0 < P + N := by omega
  let c := diagBoundSeq N P
  let z := diagTargetSeq ξ s γ
  obtain ⟨φ, hφ_mono, hφP⟩ := Filter.extraction_of_frequently_atTop hfreq
  let k' := k ∘ φ
  have hk'_mono : StrictMono k' := hk_mono.comp hφ_mono
  have hlim' : Tendsto (fun idx ↦ f^[k' idx] p) atTop (𝓝 q') := hlim.comp hφ_mono.tendsto_atTop
  choose m hm1 hm2 using hφP
  let n : ℕ → ℕ := fun idx ↦ (Nat.unpair (m idx)).1
  let jIdx : ℕ → ℕ := fun idx ↦ (Nat.unpair (m idx)).2
  let off : ℕ → ℕ := fun idx ↦ k' idx - specBlockStart c M (2 * m idx + 1)
  let L : ℕ → ℕ := fun idx ↦ c (2 * m idx + 1) - off idx
  rcases exists_subseq_const_or_tendsto L with ⟨L₀, ψ, hψ_mono, hL₀⟩ | ⟨ψ, hψ_mono, hL_tend⟩
  · let k'' := k' ∘ ψ
    have hk''_mono : StrictMono k'' := hk'_mono.comp hψ_mono
    have hlim'' : Tendsto (fun idx ↦ f^[k'' idx] p) atTop (𝓝 q') :=
      hlim'.comp hψ_mono.tendsto_atTop
    have heq_s : ∀ idx : ℕ,
        k'' idx + (L₀ + 1 + M) = specBlockStart c M (2 * m (ψ idx) + 2) := fun idx ↦ by
      have hm1t : specBlockStart c M (2 * m (ψ idx) + 1) ≤ k' (ψ idx) := hm1 (ψ idx)
      have hm2t : k' (ψ idx) ≤ specBlockStart c M (2 * m (ψ idx) + 1) +
          c (2 * m (ψ idx) + 1) := hm2 (ψ idx)
      have hLt : c (2 * m (ψ idx) + 1) - (k' (ψ idx) -
          specBlockStart c M (2 * m (ψ idx) + 1)) = L₀ := hL₀ idx
      have hst : specBlockStart c M (2 * m (ψ idx) + 2) =
          specBlockStart c M (2 * m (ψ idx) + 1) + c (2 * m (ψ idx) + 1) + 1 + M :=
        specBlockStart_succ c M (2 * m (ψ idx) + 1)
      have hk_def : k'' idx = k' (ψ idx) := rfl
      omega
    have hlim_s := tendsto_s_of_specBlockStart_add hexp hη hp hk''_mono heq_s
    have hlim_w : Tendsto (fun idx ↦ f^[L₀ + 1 + M] (f^[k'' idx] p))
        atTop (𝓝 (f^[L₀ + 1 + M] q')) :=
      ((hf.iterate (L₀ + 1 + M)).tendsto q').comp hlim''
    exact false_of_iterate_eq_of_mem_orbitBlockSet hPN ht₀s ht₁s hq'_E
      (tendsto_nhds_unique hlim_w hlim_s)
  · let k'' := k' ∘ ψ
    have hlim'' : Tendsto (fun idx ↦ f^[k'' idx] p) atTop (𝓝 q') :=
      hlim'.comp hψ_mono.tendsto_atTop
    let seq : ℕ → X := fun idx ↦ f^[off (ψ idx)] (γ (n (ψ idx)) (jIdx (ψ idx)))
    have hseq_mem : ∀ idx : ℕ, seq idx ∈ closureOmegaOrbitBlockSet f t ε N P χ := fun idx ↦
      (mapsTo_closureOmegaOrbitBlockSet hf t ε N P χ).iterate (off (ψ idx))
        (hγ_mem (n (ψ idx)) (jIdx (ψ idx)))
    have hdist_bnd : ∀ idx : ℕ,
        dist (f^[k'' idx] p) (seq idx) < η * lam ^ (-(L (ψ idx) : ℤ)) := by
      intro idx
      refine dist_lt_mul_zpow_neg_of_isLocallyExpandingWith hexp fun u hu ↦ ?_
      have hm1t : specBlockStart c M (2 * m (ψ idx) + 1) ≤ k' (ψ idx) := hm1 (ψ idx)
      have hm2t : k' (ψ idx) ≤ specBlockStart c M (2 * m (ψ idx) + 1) +
          c (2 * m (ψ idx) + 1) := hm2 (ψ idx)
      have hle_c : off (ψ idx) + u ≤ c (2 * m (ψ idx) + 1) := by
        dsimp only [L, off] at hu ⊢
        omega
      have hstep := hp (2 * m (ψ idx) + 1) (off (ψ idx) + u) hle_c
      have hk_eq : k'' idx + u =
          specBlockStart c M (2 * m (ψ idx) + 1) + (off (ψ idx) + u) := by
        have hk_def : k'' idx = k' (ψ idx) := rfl
        dsimp only [off]
        omega
      have hz_eq : z (2 * m (ψ idx) + 1) = γ (n (ψ idx)) (jIdx (ψ idx)) :=
        diagTargetSeq_two_mul_add_one ξ s γ (m (ψ idx))
      change dist (f^[specBlockStart c M (2 * m (ψ idx) + 1) + (off (ψ idx) + u)] p)
        (f^[off (ψ idx) + u] (z (2 * m (ψ idx) + 1))) < ε / 8 at hstep
      rw [hz_eq, ← hk_eq, add_comm (k'' idx) u, add_comm (off (ψ idx)) u,
        Function.iterate_add_apply, Function.iterate_add_apply] at hstep
      exact hstep.trans (by linarith)
    have hseq_lim : Tendsto seq atTop (𝓝 q') :=
      tendsto_of_dist_lt_mul_zpow_neg (isLocallyExpandingWith_iff.mp hexp).2.1
        hlim'' hL_tend hdist_bnd
    have hq'_H : q' ∈ closureOmegaOrbitBlockSet f t ε N P χ :=
      (isClosed_closureOmegaOrbitBlockSet f t ε N P χ).mem_of_tendsto hseq_lim
        (Eventually.of_forall hseq_mem)
    exact Set.disjoint_left.mp
      (disjoint_orbitBlockSet_closureOmegaOrbitBlockSet hf hN hNP hε ht₀₁ hα'_not) hq'_E hq'_H

private lemma disjoint_case_s_block {X : Type*} [MetricSpace X] {f : X → X}
    {t : Fin 2 → X} {s : X} {ε : ℝ} (hε : 0 < ε)
    (ht₀s : 2 * ε < setDist (forwardOrbit f (t 0)) (forwardOrbit f s))
    (ht₁s : 2 * ε < setDist (forwardOrbit f (t 1)) (forwardOrbit f s))
    {N P M : ℕ} {ξ : X} {γ : ℕ → ℕ → X} {p q' : X}
    (hp : ∀ r j : ℕ, j ≤ diagBoundSeq N P r →
      dist (f^[specBlockStart (diagBoundSeq N P) M r + j] p)
        (f^[j] (diagTargetSeq ξ s γ r)) < ε / 8)
    {α' : ℕ → Fin 2} (hq'_E : q' ∈ orbitBlockSet f t ε N P α')
    {k : ℕ → ℕ} (hlim : Tendsto (fun n ↦ f^[k n] p) atTop (𝓝 q'))
    (hfreq : ∃ᶠ r in atTop, ∃ m : ℕ,
      specBlockStart (diagBoundSeq N P) M (2 * m + 2) ≤ k r ∧
        k r ≤ specBlockStart (diagBoundSeq N P) M (2 * m + 2) +
          diagBoundSeq N P (2 * m + 2)) : False := by
  obtain ⟨φ, hφ_mono, hφP⟩ := Filter.extraction_of_frequently_atTop hfreq
  let k' := k ∘ φ
  have hlim' : Tendsto (fun idx ↦ f^[k' idx] p) atTop (𝓝 q') := hlim.comp hφ_mono.tendsto_atTop
  obtain ⟨idx, hidx⟩ := (Metric.tendsto_nhds.mp hlim' (ε / 8) (div_pos hε (by norm_num))).exists
  obtain ⟨m, hm1, hm2⟩ := hφP idx
  let off : ℕ := k' idx - specBlockStart (diagBoundSeq N P) M (2 * m + 2)
  have hk_def : k' idx = k (φ idx) := rfl
  rw [diagBoundSeq_two_mul_add_two] at hm2
  have hoff_le : off ≤ m := by dsimp only [off]; omega
  have hstep := hp (2 * m + 2) off (by simpa only [diagBoundSeq_two_mul_add_two] using hoff_le)
  rw [diagTargetSeq_two_mul_add_two,
    show specBlockStart (diagBoundSeq N P) M (2 * m + 2) + off = k' idx by
      dsimp only [off]
      omega] at hstep
  have hq'_t : dist q' (t (α' 0)) ≤ ε / 2 := by
    have hmem0 : orbitBlockStart N P 0 ∈
        Set.Icc (orbitBlockStart N P 0) (orbitBlockEnd N P 0) :=
      ⟨le_rfl, orbitBlockStart_le_orbitBlockEnd N P 0⟩
    simpa only [orbitBlockStart_zero, Function.iterate_zero, id_eq, Nat.sub_zero] using
      mem_orbitBlockSet_iff.mp hq'_E 0 (orbitBlockStart N P 0) hmem0
  have hsep : 2 * ε < setDist (forwardOrbit f (t (α' 0))) (forwardOrbit f s) := by
    by_cases h0 : α' 0 = 0
    · rw [h0]; exact ht₀s
    · have h1 : α' 0 = 1 := by omega
      rw [h1]; exact ht₁s
  have hsd : setDist (forwardOrbit f (t (α' 0))) (forwardOrbit f s) ≤
      dist (t (α' 0)) (f^[off] s) :=
    setDist_le_dist (iterate_mem_forwardOrbit f _ 0) (iterate_mem_forwardOrbit f s off)
  have htri : dist (t (α' 0)) (f^[off] s) ≤
      dist (t (α' 0)) q' + (dist q' (f^[k' idx] p) + dist (f^[k' idx] p) (f^[off] s)) :=
    (dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _))
  rw [dist_comm (t (α' 0)) q', dist_comm q' (f^[k' idx] p)] at htri
  linarith

private lemma disjoint_case_gamma_gap {X : Type*} [MetricSpace X] {f : X → X}
    (hf : Continuous f) {η lam : ℝ} (hexp : IsLocallyExpandingWith f η lam) {t : Fin 2 → X}
    {s : X} {ε : ℝ} (hε : 0 < ε) (hη : 2 * ε < η)
    (ht₀₁ : 2 * ε < setDist (forwardOrbit f (t 0)) (forwardOrbit f (t 1)))
    (ht₀s : 2 * ε < setDist (forwardOrbit f (t 0)) (forwardOrbit f s))
    (ht₁s : 2 * ε < setDist (forwardOrbit f (t 1)) (forwardOrbit f s))
    {N P M : ℕ} (hN : 0 < N) (hNP : N < P) {β χ : ℕ → Fin 2}
    (hdisj : Disjoint (forwardOrbitClosure (oneSidedShift (A := Fin 2)) β)
      (forwardOrbitClosure (oneSidedShift (A := Fin 2)) χ))
    {ξ : X} {γ : ℕ → ℕ → X}
    (hγ_mem : ∀ n k : ℕ, γ n k ∈ closureOmegaOrbitBlockSet f t ε N P χ) {p q' : X}
    (hp : ∀ r j : ℕ, j ≤ diagBoundSeq N P r →
      dist (f^[specBlockStart (diagBoundSeq N P) M r + j] p)
        (f^[j] (diagTargetSeq ξ s γ r)) < ε / 8)
    {α' : ℕ → Fin 2} (hq'_E : q' ∈ orbitBlockSet f t ε N P α')
    (hα'_om : α' ∈ discreteOmegaLimit (oneSidedShift (A := Fin 2)) β)
    {k : ℕ → ℕ} (hk_mono : StrictMono k) (hlim : Tendsto (fun n ↦ f^[k n] p) atTop (𝓝 q'))
    (hfreq : ∃ᶠ r in atTop, ∃ m : ℕ,
      k r < specBlockStart (diagBoundSeq N P) M (2 * m + 1) ∧
        specBlockStart (diagBoundSeq N P) M (2 * m + 1) - k r ≤ M) : False := by
  have hPN : 0 < P + N := by omega
  let c := diagBoundSeq N P
  let z := diagTargetSeq ξ s γ
  obtain ⟨φ, hφ_mono, hφP⟩ := Filter.extraction_of_frequently_atTop hfreq
  let k' := k ∘ φ
  have hk'_mono : StrictMono k' := hk_mono.comp hφ_mono
  have hlim' : Tendsto (fun idx ↦ f^[k' idx] p) atTop (𝓝 q') := hlim.comp hφ_mono.tendsto_atTop
  choose m hm_lt hm_le using hφP
  obtain ⟨w₀, _, hw₀_freq⟩ := exists_frequently_eq_of_le hm_le
  obtain ⟨ψ, hψ_mono, hw₀_val⟩ := Filter.extraction_of_frequently_atTop hw₀_freq
  let k'' := k' ∘ ψ
  have hk''_mono : StrictMono k'' := hk'_mono.comp hψ_mono
  have hlim'' : Tendsto (fun idx ↦ f^[k'' idx] p) atTop (𝓝 q') := hlim'.comp hψ_mono.tendsto_atTop
  let n : ℕ → ℕ := fun idx ↦ (Nat.unpair (m (ψ idx))).1
  let jIdx : ℕ → ℕ := fun idx ↦ (Nat.unpair (m (ψ idx))).2
  rcases exists_subseq_const_or_tendsto n with ⟨n₀, θ, hθ_mono, hn₀⟩ | ⟨θ, hθ_mono, hn_tend⟩
  · let k''' := k'' ∘ θ
    have hk'''_mono : StrictMono k''' := hk''_mono.comp hθ_mono
    have hlim''' : Tendsto (fun idx ↦ f^[k''' idx] p) atTop (𝓝 q') :=
      hlim''.comp hθ_mono.tendsto_atTop
    have heq_s : ∀ idx : ℕ, k''' idx + (w₀ + orbitBlockEnd N P n₀ + 1 + M) =
        specBlockStart c M (2 * m (ψ (θ idx)) + 2) := fun idx ↦ by
      have hw_eq : specBlockStart c M (2 * m (ψ (θ idx)) + 1) - k' (ψ (θ idx)) = w₀ :=
        hw₀_val (θ idx)
      have hlt : k' (ψ (θ idx)) < specBlockStart c M (2 * m (ψ (θ idx)) + 1) :=
        hm_lt (ψ (θ idx))
      have hst : specBlockStart c M (2 * m (ψ (θ idx)) + 2) =
          specBlockStart c M (2 * m (ψ (θ idx)) + 1) + c (2 * m (ψ (θ idx)) + 1) + 1 + M :=
        specBlockStart_succ c M (2 * m (ψ (θ idx)) + 1)
      have hc_eq : c (2 * m (ψ (θ idx)) + 1) = orbitBlockEnd N P n₀ := by
        change diagBoundSeq N P (2 * m (ψ (θ idx)) + 1) = orbitBlockEnd N P n₀
        rw [diagBoundSeq_two_mul_add_one]
        exact congrArg (orbitBlockEnd N P) (hn₀ idx)
      have hk_def : k''' idx = k' (ψ (θ idx)) := rfl
      rw [hst, hc_eq]
      omega
    have hlim_s := tendsto_s_of_specBlockStart_add hexp hη hp hk'''_mono heq_s
    have hlim_w : Tendsto (fun idx ↦ f^[w₀ + orbitBlockEnd N P n₀ + 1 + M] (f^[k''' idx] p))
        atTop (𝓝 (f^[w₀ + orbitBlockEnd N P n₀ + 1 + M] q')) :=
      ((hf.iterate (w₀ + orbitBlockEnd N P n₀ + 1 + M)).tendsto q').comp hlim'''
    exact false_of_iterate_eq_of_mem_orbitBlockSet hPN ht₀s ht₁s hq'_E
      (tendsto_nhds_unique hlim_w hlim_s)
  · let k''' := k'' ∘ θ
    have hlim''' : Tendsto (fun idx ↦ f^[k''' idx] p) atTop (𝓝 q') :=
      hlim''.comp hθ_mono.tendsto_atTop
    let seq : ℕ → X := fun idx ↦ γ (n (θ idx)) (jIdx (θ idx))
    have hseq_mem : ∀ idx : ℕ, seq idx ∈ closureOmegaOrbitBlockSet f t ε N P χ := fun idx ↦
      hγ_mem (n (θ idx)) (jIdx (θ idx))
    have hdist_bnd : ∀ idx : ℕ,
        dist (f^[w₀] (f^[k''' idx] p)) (seq idx) <
          η * lam ^ (-(orbitBlockEnd N P (n (θ idx)) : ℤ)) := by
      intro idx
      refine dist_lt_mul_zpow_neg_of_isLocallyExpandingWith hexp fun u hu ↦ ?_
      have hc_eq : diagBoundSeq N P (2 * m (ψ (θ idx)) + 1) = orbitBlockEnd N P (n (θ idx)) :=
        diagBoundSeq_two_mul_add_one N P (m (ψ (θ idx)))
      have hstep := hp (2 * m (ψ (θ idx)) + 1) u (hc_eq ▸ hu)
      have hw_eq : specBlockStart c M (2 * m (ψ (θ idx)) + 1) - k' (ψ (θ idx)) = w₀ :=
        hw₀_val (θ idx)
      have hlt : k' (ψ (θ idx)) < specBlockStart c M (2 * m (ψ (θ idx)) + 1) :=
        hm_lt (ψ (θ idx))
      have hk_def : k''' idx = k' (ψ (θ idx)) := rfl
      have hk_eq : k''' idx + w₀ = specBlockStart c M (2 * m (ψ (θ idx)) + 1) := by omega
      have hz_eq : z (2 * m (ψ (θ idx)) + 1) = seq idx :=
        diagTargetSeq_two_mul_add_one ξ s γ (m (ψ (θ idx)))
      change dist (f^[specBlockStart c M (2 * m (ψ (θ idx)) + 1) + u] p)
        (f^[u] (z (2 * m (ψ (θ idx)) + 1))) < ε / 8 at hstep
      rw [hz_eq, ← hk_eq, show k''' idx + w₀ + u = u + (w₀ + k''' idx) by omega,
        Function.iterate_add_apply, Function.iterate_add_apply] at hstep
      exact hstep.trans (by linarith)
    have hb_tend : Tendsto (fun idx ↦ orbitBlockEnd N P (n (θ idx))) atTop atTop :=
      (tendsto_orbitBlockEnd_atTop hPN).comp hn_tend
    have hlim_w : Tendsto (fun idx ↦ f^[w₀] (f^[k''' idx] p)) atTop (𝓝 (f^[w₀] q')) :=
      ((hf.iterate w₀).tendsto q').comp hlim'''
    have hseq_lim : Tendsto seq atTop (𝓝 (f^[w₀] q')) :=
      tendsto_of_dist_lt_mul_zpow_neg (isLocallyExpandingWith_iff.mp hexp).2.1
        hlim_w hb_tend hdist_bnd
    have hfw_H : f^[w₀] q' ∈ closureOmegaOrbitBlockSet f t ε N P χ :=
      (isClosed_closureOmegaOrbitBlockSet f t ε N P χ).mem_of_tendsto hseq_lim
        (Eventually.of_forall hseq_mem)
    have hw₀_le : w₀ ≤ orbitBlockStart N P w₀ := id_le_orbitBlockStart hPN w₀
    let g₁ : ℕ := orbitBlockStart N P w₀ - w₀
    have hg₁ : g₁ + w₀ = orbitBlockStart N P w₀ := Nat.sub_add_cancel hw₀_le
    have hfg_H : f^[g₁] (f^[w₀] q') ∈ closureOmegaOrbitBlockSet f t ε N P χ :=
      (mapsTo_closureOmegaOrbitBlockSet hf t ε N P χ).iterate g₁ hfw_H
    have hfg_E : f^[g₁] (f^[w₀] q') ∈
        orbitBlockSet f t ε N P ((oneSidedShift (A := Fin 2))^[w₀] α') := by
      rw [← Function.iterate_add_apply f g₁ w₀ q', hg₁]
      exact iterate_orbitBlockStart_mem_orbitBlockSet hq'_E w₀
    have hα''_not : (oneSidedShift (A := Fin 2))^[w₀] α' ∉
        forwardOrbitClosure (oneSidedShift (A := Fin 2)) χ := fun hmem ↦
      Set.disjoint_left.mp hdisj
        (discreteOmegaLimit_subset_forwardOrbitClosure (oneSidedShift (A := Fin 2)) β
          (iterate_mem_discreteOmegaLimit continuous_oneSidedShift hα'_om w₀))
        hmem
    exact Set.disjoint_left.mp
      (disjoint_orbitBlockSet_closureOmegaOrbitBlockSet hf hN hNP hε ht₀₁ hα''_not)
      hfg_E hfg_H

private lemma disjoint_case_s_gap {X : Type*} [MetricSpace X] {f : X → X} (hf : Continuous f)
    {η lam : ℝ} (hexp : IsLocallyExpandingWith f η lam) {t : Fin 2 → X} {s : X} {ε : ℝ}
    (hη : 2 * ε < η)
    (ht₀s : 2 * ε < setDist (forwardOrbit f (t 0)) (forwardOrbit f s))
    (ht₁s : 2 * ε < setDist (forwardOrbit f (t 1)) (forwardOrbit f s))
    {N P M : ℕ} (hPN : 0 < P + N) {ξ : X} {γ : ℕ → ℕ → X} {p q' : X}
    (hp : ∀ r j : ℕ, j ≤ diagBoundSeq N P r →
      dist (f^[specBlockStart (diagBoundSeq N P) M r + j] p)
        (f^[j] (diagTargetSeq ξ s γ r)) < ε / 8)
    {α' : ℕ → Fin 2} (hq'_E : q' ∈ orbitBlockSet f t ε N P α')
    {k : ℕ → ℕ} (hk_mono : StrictMono k) (hlim : Tendsto (fun n ↦ f^[k n] p) atTop (𝓝 q'))
    (hfreq : ∃ᶠ r in atTop, ∃ m : ℕ,
      k r < specBlockStart (diagBoundSeq N P) M (2 * m + 2) ∧
        specBlockStart (diagBoundSeq N P) M (2 * m + 2) - k r ≤ M) : False := by
  let c := diagBoundSeq N P
  obtain ⟨φ, hφ_mono, hφP⟩ := Filter.extraction_of_frequently_atTop hfreq
  let k' := k ∘ φ
  have hk'_mono : StrictMono k' := hk_mono.comp hφ_mono
  have hlim' : Tendsto (fun idx ↦ f^[k' idx] p) atTop (𝓝 q') := hlim.comp hφ_mono.tendsto_atTop
  choose m hm_lt hm_le using hφP
  obtain ⟨w₀, _, hw₀_freq⟩ := exists_frequently_eq_of_le hm_le
  obtain ⟨ψ, hψ_mono, hw₀_val⟩ := Filter.extraction_of_frequently_atTop hw₀_freq
  let k'' := k' ∘ ψ
  have hk''_mono : StrictMono k'' := hk'_mono.comp hψ_mono
  have hlim'' : Tendsto (fun idx ↦ f^[k'' idx] p) atTop (𝓝 q') := hlim'.comp hψ_mono.tendsto_atTop
  have heq_s : ∀ idx : ℕ, k'' idx + w₀ = specBlockStart c M (2 * m (ψ idx) + 2) := fun idx ↦ by
    have hw_eq : specBlockStart c M (2 * m (ψ idx) + 2) - k' (ψ idx) = w₀ := hw₀_val idx
    have hlt : k' (ψ idx) < specBlockStart c M (2 * m (ψ idx) + 2) := hm_lt (ψ idx)
    have hk_def : k'' idx = k' (ψ idx) := rfl
    omega
  have hlim_s := tendsto_s_of_specBlockStart_add hexp hη hp hk''_mono heq_s
  have hlim_w : Tendsto (fun idx ↦ f^[w₀] (f^[k'' idx] p)) atTop (𝓝 (f^[w₀] q')) :=
    ((hf.iterate w₀).tendsto q').comp hlim''
  exact false_of_iterate_eq_of_mem_orbitBlockSet hPN ht₀s ht₁s hq'_E
    (tendsto_nhds_unique hlim_w hlim_s)

/-- If $\beta, \chi \in 2^\omega$ have disjoint forward shift orbit closures
$\overline{\mathrm{Orb}_\sigma(\beta)} \cap \overline{\mathrm{Orb}_\sigma(\chi)} = \emptyset$,
and `p` `(ε / 8)`-shadows the interleaved diagonal schedule built from `γ : ℕ → ℕ → X` inside
`H_χ`, then `ω_f(p) ∩ H'_β = ∅`. -/
theorem disjoint_discreteOmegaLimit_omegaOrbitBlockSet {X : Type*} [MetricSpace X] {f : X → X}
    (hf : Continuous f) {η lam : ℝ} (hexp : IsLocallyExpandingWith f η lam) {t : Fin 2 → X}
    {s : X} {ε : ℝ} (hε : 0 < ε) (hη : 2 * ε < η)
    (ht₀₁ : 2 * ε < setDist (forwardOrbit f (t 0)) (forwardOrbit f (t 1)))
    (ht₀s : 2 * ε < setDist (forwardOrbit f (t 0)) (forwardOrbit f s))
    (ht₁s : 2 * ε < setDist (forwardOrbit f (t 1)) (forwardOrbit f s))
    {N P M : ℕ} (hN : 0 < N) (hNP : N < P) {β χ : ℕ → Fin 2}
    (hdisj : Disjoint (forwardOrbitClosure (oneSidedShift (A := Fin 2)) β)
      (forwardOrbitClosure (oneSidedShift (A := Fin 2)) χ))
    {ξ : X} {γ : ℕ → ℕ → X}
    (hγ_mem : ∀ n k : ℕ, γ n k ∈ closureOmegaOrbitBlockSet f t ε N P χ) {p : X}
    (hp : ∀ r j : ℕ, j ≤ diagBoundSeq N P r →
      dist (f^[specBlockStart (diagBoundSeq N P) M r + j] p)
        (f^[j] (diagTargetSeq ξ s γ r)) < ε / 8) :
    Disjoint (discreteOmegaLimit f p) (omegaOrbitBlockSet f t ε N P β) := by
  have hPN : 0 < P + N := by omega
  let c := diagBoundSeq N P
  rw [Set.disjoint_left]
  intro q hq_om hq_H
  obtain ⟨α, hα_om, hq_G⟩ := mem_omegaOrbitBlockSet_iff.mp hq_H
  obtain ⟨v, e, he, rfl⟩ := mem_orbitBlockOrbit_iff.mp hq_G
  have hv_le : v ≤ orbitBlockStart N P v := id_le_orbitBlockStart hPN v
  let g₀ : ℕ := orbitBlockStart N P v - v
  have hg₀ : g₀ + v = orbitBlockStart N P v := Nat.sub_add_cancel hv_le
  let q' : X := f^[g₀] (f^[v] e)
  let α' : ℕ → Fin 2 := (oneSidedShift (A := Fin 2))^[v] α
  have hq'_E : q' ∈ orbitBlockSet f t ε N P α' := by
    dsimp only [q']
    rw [← Function.iterate_add_apply, hg₀]
    exact iterate_orbitBlockStart_mem_orbitBlockSet he v
  have hα'_om : α' ∈ discreteOmegaLimit (oneSidedShift (A := Fin 2)) β :=
    iterate_mem_discreteOmegaLimit continuous_oneSidedShift hα_om v
  have hα'_not : α' ∉ forwardOrbitClosure (oneSidedShift (A := Fin 2)) χ := fun hmem ↦
    Set.disjoint_left.mp hdisj
      (discreteOmegaLimit_subset_forwardOrbitClosure (oneSidedShift (A := Fin 2)) β hα'_om) hmem
  obtain ⟨k, hk_mono, hlim⟩ := mem_discreteOmegaLimit_iff_exists_strictMono.mp
    (iterate_mem_discreteOmegaLimit hf hq_om g₀)
  have hclass : ∀ r : ℕ, 1 ≤ r →
      (∃ m : ℕ, specBlockStart c M (2 * m + 1) ≤ k r ∧
        k r ≤ specBlockStart c M (2 * m + 1) + c (2 * m + 1)) ∨
      (∃ m : ℕ, specBlockStart c M (2 * m + 2) ≤ k r ∧
        k r ≤ specBlockStart c M (2 * m + 2) + c (2 * m + 2)) ∨
      (∃ m : ℕ, k r < specBlockStart c M (2 * m + 1) ∧
        specBlockStart c M (2 * m + 1) - k r ≤ M) ∨
      (∃ m : ℕ, k r < specBlockStart c M (2 * m + 2) ∧
        specBlockStart c M (2 * m + 2) - k r ≤ M) := by
    intro r hr
    have hkr : 1 ≤ k r := le_trans hr (hk_mono.id_le r)
    rcases nat_classify_specBlock c M (k r) with ⟨b, hb1, hb2⟩ | ⟨b, _, hb2, hb3⟩
    · have hb_ne : b ≠ 0 := by
        rintro rfl
        have hc0 : c 0 = 0 := diagBoundSeq_zero N P
        have hs0 : specBlockStart c M 0 = 0 := specBlockStart_zero c M
        omega
      rcases Nat.even_or_odd (b - 1) with ⟨m, hm⟩ | ⟨m, hm⟩
      · obtain rfl : b = 2 * m + 1 := by omega
        exact Or.inl ⟨m, hb1, hb2⟩
      · obtain rfl : b = 2 * m + 2 := by omega
        exact Or.inr (Or.inl ⟨m, hb1, hb2⟩)
    · rcases Nat.even_or_odd b with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hb_eq : b + 1 = 2 * m + 1 := by omega
        rw [hb_eq] at hb2 hb3
        exact Or.inr (Or.inr (Or.inl ⟨m, hb2, hb3⟩))
      · have hb_eq : b + 1 = 2 * m + 2 := by omega
        rw [hb_eq] at hb2 hb3
        exact Or.inr (Or.inr (Or.inr ⟨m, hb2, hb3⟩))
  rcases exists_frequently_of_forall_ge hclass with hP₁ | hP₂ | hP₃ | hP₄
  · exact disjoint_case_gamma_block hf hexp hε hη ht₀₁ ht₀s ht₁s hN hNP hγ_mem hp
      hq'_E hα'_not hk_mono hlim hP₁
  · exact disjoint_case_s_block hε ht₀s ht₁s hp hq'_E hlim hP₂
  · exact disjoint_case_gamma_gap hf hexp hε hη ht₀₁ ht₀s ht₁s hN hNP hdisj hγ_mem hp
      hq'_E hα'_om hk_mono hlim hP₃
  · exact disjoint_case_s_gap hf hexp hη ht₀s ht₁s hPN hp hq'_E hk_mono hlim hP₄

end LimitDisjointness

/-! ### 4. Main Theorem, open-set uncountability corollary, and Baire space witness -/

section MainTheorem

/-- Let `(X, f)` be a continuous, surjective, locally distance-expanding dynamical system on a
Lindelöf metric space `X` satisfying the infinite orbit specification property
`Dynamics.HasInfiniteOrbitSpecification f`. If there exist three points `t₀, t₁, s : X` whose
forward orbit closures are pairwise at strictly positive `Papers.arxiv_2305_16168.setDist`
distance from one
another, then `(X, f)` exhibits dense `ω`-chaos.

Uncountability of every nonempty open subset of `X` is not required as an assumption and follows
a posteriori from
`Papers.arxiv_2305_16168.not_countable_of_isOpen_nonempty_of_exhibitsDenseOmegaChaos`. -/
theorem exhibitsDenseOmegaChaos_of_isLocallyExpanding_of_hasInfiniteOrbitSpecification
    {X : Type*} [MetricSpace X] [LindelofSpace X] {f : X → X}
    (hf : Continuous f) (hsurj : Function.Surjective f)
    (hexp : IsLocallyExpanding f) (hisp : HasInfiniteOrbitSpecification f)
    {t₀ t₁ s : X}
    (ht₀₁ : 0 < setDist (forwardOrbitClosure f t₀) (forwardOrbitClosure f t₁))
    (ht₀s : 0 < setDist (forwardOrbitClosure f t₀) (forwardOrbitClosure f s))
    (ht₁s : 0 < setDist (forwardOrbitClosure f t₁) (forwardOrbitClosure f s)) :
    ExhibitsDenseOmegaChaos f := by
  classical
  rw [exhibitsDenseOmegaChaos_iff_forall_ball]
  intro ξ D hD
  obtain ⟨η, lam, hexp_with⟩ := isLocallyExpanding_iff.mp hexp
  have hη_pos : 0 < η := (isLocallyExpandingWith_iff.mp hexp_with).1
  have hd₀₁ : 0 < setDist (forwardOrbit f t₀) (forwardOrbit f t₁) := by
    rwa [← setDist_forwardOrbitClosure]
  have hd₀s : 0 < setDist (forwardOrbit f t₀) (forwardOrbit f s) := by
    rwa [← setDist_forwardOrbitClosure]
  have hd₁s : 0 < setDist (forwardOrbit f t₁) (forwardOrbit f s) := by
    rwa [← setDist_forwardOrbitClosure]
  let m : ℝ := min (setDist (forwardOrbit f t₀) (forwardOrbit f t₁))
    (min (setDist (forwardOrbit f t₀) (forwardOrbit f s))
      (min (setDist (forwardOrbit f t₁) (forwardOrbit f s)) (min D η)))
  have hm_pos : 0 < m :=
    lt_min hd₀₁ (lt_min hd₀s (lt_min hd₁s (lt_min hD hη_pos)))
  let ε : ℝ := m / 4
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have hε_t₀₁ : 2 * ε < setDist (forwardOrbit f t₀) (forwardOrbit f t₁) := by
    have hm_le : m ≤ setDist (forwardOrbit f t₀) (forwardOrbit f t₁) := min_le_left _ _
    dsimp only [ε]; linarith
  have hε_t₀s : 2 * ε < setDist (forwardOrbit f t₀) (forwardOrbit f s) := by
    have hm_le : m ≤ setDist (forwardOrbit f t₀) (forwardOrbit f s) :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    dsimp only [ε]; linarith
  have hε_t₁s : 2 * ε < setDist (forwardOrbit f t₁) (forwardOrbit f s) := by
    have hm_le : m ≤ setDist (forwardOrbit f t₁) (forwardOrbit f s) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    dsimp only [ε]; linarith
  have hε_D : 2 * ε < D := by
    have hm_le : m ≤ D := le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    dsimp only [ε]; linarith
  have hε_η : 2 * ε < η := by
    have hm_le : m ≤ η := le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
    dsimp only [ε]; linarith
  obtain ⟨N, hN_pos, hN_spec⟩ := hasInfiniteOrbitSpecification_iff.mp hisp (ε / 2) (half_pos hε_pos)
  let P : ℕ := N + 1
  have hNP : N < P := Nat.lt_succ_self N
  have hPN : 0 < P + N := by omega
  let t : Fin 2 → X := ![t₀, t₁]
  have ht_sep : 2 * ε < setDist (forwardOrbit f (t 0)) (forwardOrbit f (t 1)) := by
    simpa only [t, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using hε_t₀₁
  have ht₀_sep : 2 * ε < setDist (forwardOrbit f (t 0)) (forwardOrbit f s) := by
    simpa only [t, Matrix.cons_val_zero] using hε_t₀s
  have ht₁_sep : 2 * ε < setDist (forwardOrbit f (t 1)) (forwardOrbit f s) := by
    simpa only [t, Matrix.cons_val_one, Matrix.cons_val_fin_one] using hε_t₁s
  have hE_ne : ∀ α : ℕ → Fin 2, (orbitBlockSet f t ε N P α).Nonempty :=
    nonempty_orbitBlockSet_of_witness hsurj t hN_pos hN_spec P
  obtain ⟨M, _, hM_spec⟩ := hasInfiniteOrbitSpecification_iff.mp hisp (ε / 8)
    (div_pos hε_pos (by norm_num))
  choose γ hγ_mem hγ_cov using fun β : ℕ → Fin 2 ↦
    exists_orbitBlockCoverSeq hf hε_pos hE_ne β
  choose p hp_ball hp_γ hp_s hp_all using fun β : ℕ → Fin 2 ↦
    exists_diagShadowPoint hsurj hM_spec ξ s (γ β) N P
  obtain ⟨W, hW_unc, _, hW_om_unc, hW_disj⟩ :=
    exists_uncountable_sturmian_disjoint_orbit_closures
  have hsub_ball : p '' W ⊆ Metric.ball ξ D := by
    rintro _ ⟨β, _, rfl⟩
    rw [Metric.mem_ball]
    exact (hp_ball β).trans (by linarith)
  have hp_inj : Set.InjOn p W := by
    intro β hβ χ hχ heq
    by_contra hne
    have hdisj_om : Disjoint (discreteOmegaLimit f (p χ)) (omegaOrbitBlockSet f t ε N P β) :=
      disjoint_discreteOmegaLimit_omegaOrbitBlockSet hf hexp_with hε_pos hε_η ht_sep ht₀_sep
        ht₁_sep hN_pos hNP (hW_disj hβ hχ hne) (hγ_mem χ) (hp_all χ)
    have hH'_sub : omegaOrbitBlockSet f t ε N P β ⊆ discreteOmegaLimit f (p β) :=
      (omegaOrbitBlockSet_subset_closureOmegaOrbitBlockSet f t ε N P β).trans
        (Set.subset_union_left.trans
          (closureOmegaOrbitBlockSet_union_singleton_subset_discreteOmegaLimit
            hexp_with hε_η hPN (hγ_cov β) (hp_γ β) (hp_s β)))
    have hH'_ne : (omegaOrbitBlockSet f t ε N P β).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact not_countable_omegaOrbitBlockSet hE_ne ht_sep (hW_om_unc β hβ)
        (hempty ▸ Set.countable_empty)
    obtain ⟨x, hx⟩ := hH'_ne
    exact Set.disjoint_left.mp hdisj_om (heq ▸ hH'_sub hx) hx
  have hper_shift_cnt : (Function.periodicPts (oneSidedShift (A := Fin 2))).Countable := by
    have heq : Function.periodicPts (oneSidedShift (A := Fin 2)) =
        ⋃ k : {k : ℕ // 0 < k},
          {x : ℕ → Fin 2 | Function.IsPeriodicPt (oneSidedShift (A := Fin 2)) k.1 x} := by
      ext x
      simp only [Function.mem_periodicPts, Set.mem_iUnion, Set.mem_ofPred_eq, Subtype.exists,
        exists_prop]
    rw [heq]
    refine Set.countable_iUnion fun k ↦ ?_
    have hfin : Finite {x : ℕ → Fin 2 |
        Function.IsPeriodicPt (oneSidedShift (A := Fin 2)) k.1 x} :=
      Finite.of_equiv (Fin k.1 → Fin 2) (oneSidedShiftPeriodicEquiv (Fin 2) k.2).symm
    exact Set.to_countable _
  refine ⟨p '' W, hsub_ball, fun hcnt ↦ ?_, ?_⟩
  · exact hW_unc (Set.countable_of_injective_of_countable_image hp_inj hcnt)
  · rw [isOmegaScrambled_iff]
    rintro _ ⟨β, hβ, rfl⟩ _ ⟨χ, hχ, rfl⟩ hne
    have hβχ : β ≠ χ := fun heq ↦ hne (congrArg p heq)
    have hβ_inc := closureOmegaOrbitBlockSet_union_singleton_subset_discreteOmegaLimit
      hexp_with hε_η hPN (hγ_cov β) (hp_γ β) (hp_s β)
    have hχ_inc := closureOmegaOrbitBlockSet_union_singleton_subset_discreteOmegaLimit
      hexp_with hε_η hPN (hγ_cov χ) (hp_γ χ) (hp_s χ)
    have hs_inter : (discreteOmegaLimit f (p β) ∩ discreteOmegaLimit f (p χ)).Nonempty :=
      ⟨s, hβ_inc (Or.inr rfl), hχ_inc (Or.inr rfl)⟩
    have hdisj_om : Disjoint (discreteOmegaLimit f (p χ)) (omegaOrbitBlockSet f t ε N P β) :=
      disjoint_discreteOmegaLimit_omegaOrbitBlockSet hf hexp_with hε_pos hε_η ht_sep ht₀_sep
        ht₁_sep hN_pos hNP (hW_disj hβ hχ hβχ) (hγ_mem χ) (hp_all χ)
    have hsdiff_sub : omegaOrbitBlockSet f t ε N P β ⊆
        discreteOmegaLimit f (p β) \ discreteOmegaLimit f (p χ) := fun x hx ↦
      ⟨hβ_inc (Or.inl (omegaOrbitBlockSet_subset_closureOmegaOrbitBlockSet f t ε N P β hx)),
        fun hxχ ↦ Set.disjoint_left.mp hdisj_om hxχ hx⟩
    have hsdiff_unc : ¬ (discreteOmegaLimit f (p β) \ discreteOmegaLimit f (p χ)).Countable :=
      fun hcnt ↦ not_countable_omegaOrbitBlockSet hE_ne ht_sep (hW_om_unc β hβ)
        (hcnt.mono hsdiff_sub)
    have hex_nper : ∃ α ∈ discreteOmegaLimit (oneSidedShift (A := Fin 2)) β,
        α ∉ Function.periodicPts (oneSidedShift (A := Fin 2)) := by
      by_contra! hall
      exact hW_om_unc β hβ (hper_shift_cnt.mono hall)
    obtain ⟨α, hα_om, hα_nper⟩ := hex_nper
    obtain ⟨z, hzE⟩ := hE_ne α
    have hz_om : z ∈ discreteOmegaLimit f (p β) :=
      hβ_inc (Or.inl (omegaOrbitBlockSet_subset_closureOmegaOrbitBlockSet f t ε N P β
        (mem_omegaOrbitBlockSet_iff.mpr
          ⟨α, hα_om, orbitBlockSet_subset_orbitBlockOrbit f t ε N P α hzE⟩)))
    have hz_nper : z ∉ Function.periodicPts f :=
      Set.disjoint_left.mp (disjoint_orbitBlockSet_periodicPts ht_sep hα_nper) hzE
    exact ⟨hs_inter, hsdiff_unc, ⟨z, hz_om, hz_nper⟩⟩

/-- Bundled `Papers.arxiv_2305_16168.IsSurjectiveDynamicalSystem` formulation of
`exhibitsDenseOmegaChaos_of_isLocallyExpanding_of_hasInfiniteOrbitSpecification`.
-/
theorem IsSurjectiveDynamicalSystem.exhibitsDenseOmegaChaos
    {X : Type*} [MetricSpace X] [LindelofSpace X] {f : X → X}
    [IsSurjectiveDynamicalSystem X f]
    (hexp : IsLocallyExpanding f) (hisp : HasInfiniteOrbitSpecification f)
    {t₀ t₁ s : X}
    (ht₀₁ : 0 < setDist (forwardOrbitClosure f t₀) (forwardOrbitClosure f t₁))
    (ht₀s : 0 < setDist (forwardOrbitClosure f t₀) (forwardOrbitClosure f s))
    (ht₁s : 0 < setDist (forwardOrbitClosure f t₁) (forwardOrbitClosure f s)) :
    ExhibitsDenseOmegaChaos f :=
  exhibitsDenseOmegaChaos_of_isLocallyExpanding_of_hasInfiniteOrbitSpecification
    (IsSurjectiveDynamicalSystem.continuous f) (IsSurjectiveDynamicalSystem.surjective f)
    hexp hisp ht₀₁ ht₀s ht₁s

/-- Dense `ω`-chaos forces every nonempty open subset `U ⊆ X` to be uncountable (equivalently, if
some nonempty open subset is countable, `(X, f)` cannot exhibit dense `ω`-chaos). -/
theorem not_countable_of_isOpen_nonempty_of_exhibitsDenseOmegaChaos
    {X : Type*} [TopologicalSpace X] {f : X → X} (hchaos : ExhibitsDenseOmegaChaos f)
    {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) : ¬ U.Countable := by
  intro hcnt
  obtain ⟨A, hA_sub, hA_unc, _⟩ := exhibitsDenseOmegaChaos_iff.mp hchaos U hU hne
  exact hA_unc (hcnt.mono hA_sub)

/-- Under the hypotheses of
`exhibitsDenseOmegaChaos_of_isLocallyExpanding_of_hasInfiniteOrbitSpecification` (without assuming
a priori that nonempty open sets are uncountable), every nonempty open subset `U ⊆ X` is
uncountable. -/
theorem not_countable_of_isOpen_nonempty_of_isLocallyExpanding_of_hasInfiniteOrbitSpecification
    {X : Type*} [MetricSpace X] [LindelofSpace X] {f : X → X}
    (hf : Continuous f) (hsurj : Function.Surjective f)
    (hexp : IsLocallyExpanding f) (hisp : HasInfiniteOrbitSpecification f)
    {t₀ t₁ s : X}
    (ht₀₁ : 0 < setDist (forwardOrbitClosure f t₀) (forwardOrbitClosure f t₁))
    (ht₀s : 0 < setDist (forwardOrbitClosure f t₀) (forwardOrbitClosure f s))
    (ht₁s : 0 < setDist (forwardOrbitClosure f t₁) (forwardOrbitClosure f s))
    {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) : ¬ U.Countable :=
  not_countable_of_isOpen_nonempty_of_exhibitsDenseOmegaChaos
    (exhibitsDenseOmegaChaos_of_isLocallyExpanding_of_hasInfiniteOrbitSpecification
      hf hsurj hexp hisp ht₀₁ ht₀s ht₁s)
    hU hne

/-- Disjoint-union counterexample showing that `Dynamics.ExhibitsOmegaChaos` does not imply
`Dynamics.ExhibitsDenseOmegaChaos`: equipping `(ℕ → Fin 2) ⊕ Unit` with the disjoint-union metric
and `Sum.elim (Sum.inl ∘ Dynamics.oneSidedShift (A := Fin 2)) Sum.inr` yields a surjective metric
dynamical system that exhibits `ω`-chaos (inherited from `(ℕ → Fin 2, Dynamics.oneSidedShift)`)
while containing the nonempty countable open singleton `{Sum.inr ()}` and hence failing dense
`ω`-chaos. -/
theorem exists_exhibitsOmegaChaos_not_exhibitsDenseOmegaChaos :
    ∃ (X : Type) (_ : MetricSpace X) (f : X → X),
      IsSurjectiveDynamicalSystem X f ∧
        ExhibitsOmegaChaos f ∧
        (∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ U.Countable) ∧
        ¬ ExhibitsDenseOmegaChaos f := by
  let _ : MetricSpace (Fin 2) := finTwoRealMetricSpace
  let _ : MetricSpace (ℕ → Fin 2) := numberShiftMetricSpace (Fin 2)
  let _ : MetricSpace ((ℕ → Fin 2) ⊕ Unit) := Metric.metricSpaceSum
  let σ : (ℕ → Fin 2) → (ℕ → Fin 2) := oneSidedShift (A := Fin 2)
  let f : (ℕ → Fin 2) ⊕ Unit → (ℕ → Fin 2) ⊕ Unit := Sum.elim (Sum.inl ∘ σ) Sum.inr
  have hf_cont : Continuous f :=
    (continuous_inl.comp continuous_oneSidedShift).sumElim continuous_inr
  have hf_surj : Function.Surjective f := by
    rintro (x | u)
    · obtain ⟨y, rfl⟩ := surjective_oneSidedShift (Fin 2) x
      exact ⟨Sum.inl y, rfl⟩
    · exact ⟨Sum.inr u, rfl⟩
  have hsys : IsSurjectiveDynamicalSystem ((ℕ → Fin 2) ⊕ Unit) f := ⟨hf_cont, hf_surj⟩
  have hsemi : Function.Semiconj (Sum.inl : (ℕ → Fin 2) → (ℕ → Fin 2) ⊕ Unit) σ f :=
    fun _ ↦ rfl
  have himg : ∀ x : ℕ → Fin 2,
      Sum.inl '' discreteOmegaLimit σ x = discreteOmegaLimit f (Sum.inl x) := by
    intro x
    ext w
    rw [mem_discreteOmegaLimit_iff_frequently]
    constructor
    · rintro ⟨y, hy, rfl⟩ V hV N
      obtain ⟨n, hn, hmem⟩ := mem_discreteOmegaLimit_iff_frequently.mp hy
        (Sum.inl ⁻¹' V) (continuous_inl.continuousAt hV) N
      exact ⟨n, hn, by simpa only [Set.mem_preimage, (hsemi.iterate_right n).eq x] using hmem⟩
    · intro hw
      rcases w with y | u
      · refine ⟨y, mem_discreteOmegaLimit_iff_frequently.mpr fun V hV N ↦ ?_, rfl⟩
        obtain ⟨W, hWV, hW_open, hyW⟩ := mem_nhds_iff.mp hV
        obtain ⟨n, hn, z, hzW, hzeq⟩ :=
          hw (Sum.inl '' W) ((isOpenMap_inl _ hW_open).mem_nhds ⟨y, hyW, rfl⟩) N
        rw [← (hsemi.iterate_right n).eq x] at hzeq
        exact ⟨n, hn, hWV (Sum.inl_injective hzeq ▸ hzW)⟩
      · have hu_open : IsOpen ({Sum.inr u} : Set ((ℕ → Fin 2) ⊕ Unit)) := by
          rw [isOpen_sum_iff]
          refine ⟨?_, ?_⟩
          · convert isOpen_empty
            ext x'
            simp
          · convert isOpen_univ
            ext u'
            simp [Subsingleton.elim u' u]
        obtain ⟨n, _, hmem⟩ := hw {Sum.inr u} (hu_open.mem_nhds rfl) 0
        rw [← (hsemi.iterate_right n).eq x, Set.mem_singleton_iff] at hmem
        exact absurd hmem Sum.inl_ne_inr
  obtain ⟨A, hA_unc, hA_scram⟩ :=
    exhibitsOmegaChaos_iff.mp exhibitsOmegaChaos_oneSidedShift_finTwo
  have hchaos : ExhibitsOmegaChaos f := by
    rw [exhibitsOmegaChaos_iff]
    refine ⟨Sum.inl '' A, fun hcnt ↦ ?_, ?_⟩
    · exact hA_unc (Set.countable_of_injective_of_countable_image Sum.inl_injective.injOn hcnt)
    · rw [isOmegaScrambled_iff]
      rintro _ ⟨x, hxA, rfl⟩ _ ⟨y, hyA, rfl⟩ hxy
      have hxne : x ≠ y := fun heq ↦ hxy (congrArg Sum.inl heq)
      rcases (isOmegaScrambled_iff.mp hA_scram) x hxA y hyA hxne with
        ⟨⟨w, hwx, hwy⟩, hdiff, z, hz_om, hz_nper⟩
      refine ⟨⟨Sum.inl w, himg x ▸ Set.mem_image_of_mem Sum.inl hwx,
        himg y ▸ Set.mem_image_of_mem Sum.inl hwy⟩, ?_, ⟨Sum.inl z,
        himg x ▸ Set.mem_image_of_mem Sum.inl hz_om, ?_⟩⟩
      · rw [← himg x, ← himg y, ← Set.image_sdiff Sum.inl_injective]
        exact fun hcnt ↦
          hdiff (Set.countable_of_injective_of_countable_image Sum.inl_injective.injOn hcnt)
      · rintro ⟨p, hp_pos, hp_pt⟩
        have hfp : f^[p] (Sum.inl z) = Sum.inl (σ^[p] z) :=
          ((hsemi.iterate_right p).eq z).symm
        rw [Function.IsPeriodicPt, Function.IsFixedPt, hfp] at hp_pt
        exact hz_nper ⟨p, hp_pos, Sum.inl_injective hp_pt⟩
  let U : Set ((ℕ → Fin 2) ⊕ Unit) := {Sum.inr ()}
  have hU_open : IsOpen U := by
    rw [isOpen_sum_iff]
    refine ⟨?_, ?_⟩
    · convert isOpen_empty
      ext x
      simp [U]
    · convert isOpen_univ
      ext ⟨⟩
      simp [U]
  have hU_ne : U.Nonempty := Set.singleton_nonempty (Sum.inr ())
  have hU_cnt : U.Countable := Set.countable_singleton (Sum.inr ())
  have hnot_dense : ¬ ExhibitsDenseOmegaChaos f :=
    fun hdense ↦ not_countable_of_isOpen_nonempty_of_exhibitsDenseOmegaChaos
      hdense hU_open hU_ne hU_cnt
  exact ⟨(ℕ → Fin 2) ⊕ Unit, Metric.metricSpaceSum, f, hsys, hchaos,
    ⟨U, hU_open, hU_ne, hU_cnt⟩, hnot_dense⟩

private lemma setDist_forwardOrbitClosure_const_oneSidedShift_nat {a b : ℕ} (hne : a ≠ b) :
    let _ : MetricSpace (ℕ → ℕ) := numberShiftMetricSpace ℕ
    setDist (forwardOrbitClosure (oneSidedShift (A := ℕ)) (fun _ ↦ a))
      (forwardOrbitClosure (oneSidedShift (A := ℕ)) (fun _ ↦ b)) = 2 := by
  let _ : MetricSpace (ℕ → ℕ) := numberShiftMetricSpace ℕ
  dsimp only
  have hfix : ∀ c : ℕ, forwardOrbit (oneSidedShift (A := ℕ)) (fun _ ↦ c) = {fun _ ↦ c} := by
    intro c
    ext y
    rw [mem_forwardOrbit_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨n, rfl⟩
      funext k
      rw [oneSidedShift_iterate_apply]
    · intro rfl
      exact ⟨0, rfl⟩
  rw [setDist_forwardOrbitClosure, hfix a, hfix b, setDist_singleton]
  change numberShiftDist (fun _ ↦ a) (fun _ ↦ b) = 2
  have hterm : ∀ i : ℕ, min (dist a b) 1 / (2 : ℝ) ^ i = (1 : ℝ) / (2 : ℝ) ^ i := by
    intro i
    have h1 : (1 : ℝ) ≤ dist a b := Nat.pairwise_one_le_dist hne
    rw [min_eq_right h1]
  rw [numberShiftDist_def]
  simp_rw [hterm]
  simpa only [one_div, inv_pow] using hasSum_geometric_two.tsum_eq

/-- Concrete non-compact Lindelöf intended-domain witness: on Baire space `ℕ → ℕ` equipped with
`Papers.arxiv_2305_16168.numberShiftMetricSpace ℕ` and `Dynamics.oneSidedShift`, all hypotheses
(`LindelofSpace`, uncountable nonempty open sets, local distance expansion, infinite orbit
specification, and three separated constant orbits `0^ω`, `1^ω`, `2^ω`) hold simultaneously while
`¬ CompactSpace (ℕ → ℕ)`, yielding both dense `ω`-chaos and global `ω`-chaos via
`Papers.arxiv_2305_16168.IsSurjectiveDynamicalSystem.exhibitsDenseOmegaChaos`. -/
theorem exhibitsDenseOmegaChaos_oneSidedShift_nat :
    let _ : MetricSpace (ℕ → ℕ) := numberShiftMetricSpace ℕ
    ¬ CompactSpace (ℕ → ℕ) ∧
      LindelofSpace (ℕ → ℕ) ∧
      IsSurjectiveDynamicalSystem (ℕ → ℕ) (oneSidedShift (A := ℕ)) ∧
      IsLocallyExpanding (oneSidedShift (A := ℕ)) ∧
      HasInfiniteOrbitSpecification (oneSidedShift (A := ℕ)) ∧
      (∀ U : Set (ℕ → ℕ), IsOpen U → U.Nonempty → ¬ U.Countable) ∧
      ExhibitsDenseOmegaChaos (oneSidedShift (A := ℕ)) ∧
      ExhibitsOmegaChaos (oneSidedShift (A := ℕ)) := by
  let _ : MetricSpace (ℕ → ℕ) := numberShiftMetricSpace ℕ
  have hsurj : IsSurjectiveDynamicalSystem (ℕ → ℕ) (oneSidedShift (A := ℕ)) :=
    isSurjectiveDynamicalSystem_oneSidedShift_numberShift ℕ
  have hlind : LindelofSpace (ℕ → ℕ) := lindelofSpace_pi_nat ℕ
  have hexp : IsLocallyExpanding (oneSidedShift (A := ℕ)) :=
    isLocallyExpanding_iff.mpr
      ⟨1, 3 / 2, isLocallyExpandingWith_oneSidedShift_nat_numberShift⟩
  have hisp : HasInfiniteOrbitSpecification (oneSidedShift (A := ℕ)) :=
    hasInfiniteOrbitSpecification_oneSidedShift_nat_numberShift
  have ht₀₁ : (0 : ℝ) < setDist (forwardOrbitClosure (oneSidedShift (A := ℕ)) (fun _ ↦ 0))
      (forwardOrbitClosure (oneSidedShift (A := ℕ)) (fun _ ↦ 1)) := by
    rw [setDist_forwardOrbitClosure_const_oneSidedShift_nat (by decide)]
    norm_num
  have ht₀s : (0 : ℝ) < setDist (forwardOrbitClosure (oneSidedShift (A := ℕ)) (fun _ ↦ 0))
      (forwardOrbitClosure (oneSidedShift (A := ℕ)) (fun _ ↦ 2)) := by
    rw [setDist_forwardOrbitClosure_const_oneSidedShift_nat (by decide)]
    norm_num
  have ht₁s : (0 : ℝ) < setDist (forwardOrbitClosure (oneSidedShift (A := ℕ)) (fun _ ↦ 1))
      (forwardOrbitClosure (oneSidedShift (A := ℕ)) (fun _ ↦ 2)) := by
    rw [setDist_forwardOrbitClosure_const_oneSidedShift_nat (by decide)]
    norm_num
  have hd : ExhibitsDenseOmegaChaos (oneSidedShift (A := ℕ)) :=
    IsSurjectiveDynamicalSystem.exhibitsDenseOmegaChaos hexp hisp ht₀₁ ht₀s ht₁s
  exact ⟨not_compactSpace_nat_arrow_nat, hlind, hsurj, hexp, hisp,
    fun U hU hne ↦ not_countable_of_isOpen_nonempty_pi_nat hU hne,
    hd, hd.exhibitsOmegaChaos⟩

end MainTheorem

end Papers.arxiv_2305_16168
