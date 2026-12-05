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

public import Papers.arxiv_2305_16168.Defs

/-!
# Orbit-Block Cylinders and Disjoint Limit Loci

This module formalizes the Section 3 orbit-block cylinder construction and limit-set separation
lemmas from Cordell Hammon, Jonathan Meddaugh, Jasmin Mohn, and Brian E. Raines,
*Specification and $\omega$-chaos in non-compact systems* (`arXiv:2305.16168v1`):

1. **Alternating specification/gap schedules** (`Papers.arxiv_2305_16168.orbitBlockStart`,
   `Papers.arxiv_2305_16168.orbitBlockEnd`):
   $$a_0 = 0, \qquad b_i = a_i + P, \qquad a_{i+1} = b_i + N,$$
   with explicit closed form $a_i = i(P + N)$, additivity $a_{i+h} = a_i + a_h$, strict
   monotonicity when $P + N > 0$, and gap separation $b_i + N \le a_{i+1}$.
2. **Symbolic orbit-block sets $E_\beta$** (`Papers.arxiv_2305_16168.orbitBlockSet`):
   $$E_\beta = \{x \in X : \forall i \in \mathbb{N},\; \forall j \in [a_i, b_i],\;
     d(f^j(x), f^{j - a_i}(t_{\beta_i})) \le \varepsilon / 2\},$$
   together with nonemptiness from infinite specification, topological closedness under continuous
   $f$, pairwise disjointness for distinct $\beta \ne \gamma \in 2^\omega$, absence of periodic
   points in $E_\beta$ when $\beta$ is non-periodic, and shift equivariance
   $f^{a_k}(E_\beta) \subseteq E_{\sigma^k(\beta)}$.
3. **Orbit-saturated and $\omega$-limit loci $G_\beta$, $H'_\beta$, $H_\beta$**
   (`Papers.arxiv_2305_16168.orbitBlockOrbit`, `Papers.arxiv_2305_16168.omegaOrbitBlockSet`,
   `Papers.arxiv_2305_16168.closureOmegaOrbitBlockSet`):
   forward invariance of $G_\beta$, $H'_\beta$, and $H_\beta$, nonemptiness on compact binary shift,
   uncountability of $H'_\beta$ and $H_\beta$ whenever $\omega_\sigma(\beta)$ is uncountable, and
   disjointness $E_\beta \cap H_\chi = \emptyset$ whenever
   $\beta \notin \overline{\mathrm{Orb}_\sigma(\chi)}$.

## Main declarations

- `Papers.arxiv_2305_16168.orbitBlockStart`, `Papers.arxiv_2305_16168.orbitBlockEnd`:
  alternating schedule $(a_i, b_i)$ with
  additivity, monotonicity, and gap separation lemmas.
- `Papers.arxiv_2305_16168.orbitBlockSet`,
  `Papers.arxiv_2305_16168.nonempty_orbitBlockSet_of_witness`,
  `Papers.arxiv_2305_16168.isClosed_orbitBlockSet`,
  `Papers.arxiv_2305_16168.disjoint_orbitBlockSet`,
  `Papers.arxiv_2305_16168.orbitBlockSet_inter_nonempty_iff`,
 - `Papers.arxiv_2305_16168.disjoint_orbitBlockSet_periodicPts`,
  `Papers.arxiv_2305_16168.not_hasPrimePeriod_of_mem_orbitBlockSet`,
  `Papers.arxiv_2305_16168.iterate_orbitBlockStart_mem_orbitBlockSet`: properties of $E_\beta$.
- `Papers.arxiv_2305_16168.orbitBlockOrbit`, `Papers.arxiv_2305_16168.omegaOrbitBlockSet`,
  `Papers.arxiv_2305_16168.closureOmegaOrbitBlockSet`,
  `Papers.arxiv_2305_16168.mapsTo_closureOmegaOrbitBlockSet`,
  `Papers.arxiv_2305_16168.nonempty_closureOmegaOrbitBlockSet`,
  `Papers.arxiv_2305_16168.not_countable_omegaOrbitBlockSet`,
  `Papers.arxiv_2305_16168.not_countable_closureOmegaOrbitBlockSet`,
  `Papers.arxiv_2305_16168.disjoint_orbitBlockSet_closureOmegaOrbitBlockSet`: properties of
  $G_\beta$, $H'_\beta$,
  and $H_\beta$, including uncountability and orbit-closure separation.

## Source correspondence

Corresponds to `FINALDRAFT_Lindelof_Spaces_With_Infinite_Spec.tex`,
Section 3 (lines 257–377):

- Alternating block schedule (lines 266, 290–292): `Papers.arxiv_2305_16168.orbitBlockStart`,
  `Papers.arxiv_2305_16168.orbitBlockEnd`, `Papers.arxiv_2305_16168.orbitBlockStart_add`.
- Definition of $E_\beta$ and nonemptiness (lines 269–273):
  `Papers.arxiv_2305_16168.orbitBlockSet`,
  `Papers.arxiv_2305_16168.nonempty_orbitBlockSet_of_witness`.
- Closedness and disjointness of $E_\beta$ (lines 275–283):
  `Papers.arxiv_2305_16168.isClosed_orbitBlockSet`,
  `Papers.arxiv_2305_16168.disjoint_orbitBlockSet`,
  `Papers.arxiv_2305_16168.orbitBlockSet_inter_nonempty_iff`.
- Lemma (`\label{E_beta_not_periodic}`, lines 285–308):
  `Papers.arxiv_2305_16168.disjoint_orbitBlockSet_periodicPts`,
  `Papers.arxiv_2305_16168.not_hasPrimePeriod_of_mem_orbitBlockSet`.
- Lemma (`\label{we_can_spec_images_of_beta}`, lines 312–318):
  `Papers.arxiv_2305_16168.iterate_orbitBlockStart_mem_orbitBlockSet`.
- Sets $G_\beta, H'_\beta, H_\beta$ (line 319): `Papers.arxiv_2305_16168.orbitBlockOrbit`,
  `Papers.arxiv_2305_16168.omegaOrbitBlockSet`,
  `Papers.arxiv_2305_16168.closureOmegaOrbitBlockSet`.
- Lemma (`\label{H_beta_sets_are_uncountable}`, lines 323–325):
  `Papers.arxiv_2305_16168.not_countable_omegaOrbitBlockSet`,
  `Papers.arxiv_2305_16168.not_countable_closureOmegaOrbitBlockSet`.
- Lemma (`\label{b_not_in_orb_closure_implies_Eb_not_meet_H}`, lines 336–377):
  `Papers.arxiv_2305_16168.disjoint_orbitBlockSet_closureOmegaOrbitBlockSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_16168

open PaperLib.Dynamics Dynamics Filter Function Set
open scoped Topology

/-! ### Alternating block schedule `(a_i, b_i)` -/

section BlockSchedule

/-- Start time $a_i = i (P + N)$ of the $i$-th controlled orbit block of duration $P$ separated by
$N$-step specification gaps. -/
def orbitBlockStart (N P i : ℕ) : ℕ :=
  i * (P + N)

/-- Definitional unfolding of `Papers.arxiv_2305_16168.orbitBlockStart`. -/
lemma orbitBlockStart_def (N P i : ℕ) :
    orbitBlockStart N P i = i * (P + N) := by
  rfl

/-- Initial block start $a_0 = 0$. -/
@[simp, grind =]
lemma orbitBlockStart_zero (N P : ℕ) : orbitBlockStart N P 0 = 0 :=
  Nat.zero_mul (P + N)

/-- Step recurrence $a_{i + 1} = a_i + P + N$. -/
lemma orbitBlockStart_succ (N P i : ℕ) :
    orbitBlockStart N P (i + 1) = orbitBlockStart N P i + P + N := by
  dsimp only [orbitBlockStart]
  ring

/-- Additivity of block start times: $a_{i + h} = a_i + a_h$. -/
lemma orbitBlockStart_add (N P i h : ℕ) :
    orbitBlockStart N P (i + h) = orbitBlockStart N P i + orbitBlockStart N P h := by
  dsimp only [orbitBlockStart]
  ring

/-- Strict monotonicity of `Papers.arxiv_2305_16168.orbitBlockStart N P` whenever `0 < P + N`. -/
theorem orbitBlockStart_strictMono {N P : ℕ} (hPN : 0 < P + N) :
    StrictMono (orbitBlockStart N P) :=
  strictMono_nat_of_lt_succ fun i ↦ by rw [orbitBlockStart_succ]; omega

/-- Identity lower bound `i ≤ orbitBlockStart N P i` whenever `0 < P + N`. -/
theorem id_le_orbitBlockStart {N P : ℕ} (hPN : 0 < P + N) (i : ℕ) :
    i ≤ orbitBlockStart N P i :=
  (orbitBlockStart_strictMono hPN).id_le i

/-- End time $b_i = a_i + P$ of the $i$-th controlled orbit block. -/
def orbitBlockEnd (N P i : ℕ) : ℕ :=
  orbitBlockStart N P i + P

/-- Definitional unfolding of `Papers.arxiv_2305_16168.orbitBlockEnd`. -/
lemma orbitBlockEnd_def (N P i : ℕ) :
    orbitBlockEnd N P i = orbitBlockStart N P i + P := by
  rfl

/-- Every block interval satisfies $a_i \le b_i$. -/
lemma orbitBlockStart_le_orbitBlockEnd (N P i : ℕ) :
    orbitBlockStart N P i ≤ orbitBlockEnd N P i :=
  Nat.le_add_right _ _

/-- Successive blocks are strictly separated ($b_i < a_{i + 1}$) when `0 < N`. -/
lemma orbitBlockEnd_lt_orbitBlockStart_succ {N P : ℕ} (hN : 0 < N) (i : ℕ) :
    orbitBlockEnd N P i < orbitBlockStart N P (i + 1) := by
  rw [orbitBlockEnd_def, orbitBlockStart_succ]
  omega

/-- Consecutive blocks have gap $a_{i + 1} - b_i = N$, hence $b_i + N \le a_{i + 1}$. -/
lemma orbitBlockEnd_add_le_orbitBlockStart_succ (N P i : ℕ) :
    orbitBlockEnd N P i + N ≤ orbitBlockStart N P (i + 1) := by
  rw [orbitBlockEnd_def, orbitBlockStart_succ]

/-- Shift additivity for block endpoints: $b_{i + h} = b_i + a_h$. -/
lemma orbitBlockEnd_add (N P i h : ℕ) :
    orbitBlockEnd N P (i + h) = orbitBlockEnd N P i + orbitBlockStart N P h := by
  rw [orbitBlockEnd_def, orbitBlockStart_add, orbitBlockEnd_def]
  omega

/-- Monotonicity of `Papers.arxiv_2305_16168.orbitBlockEnd N P`. -/
theorem orbitBlockEnd_mono {N P : ℕ} : Monotone (orbitBlockEnd N P) := fun i j hij ↦ by
  dsimp only [orbitBlockEnd, orbitBlockStart]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right (P + N) hij) P

/-- Divergence `orbitBlockEnd N P i → ∞` as `i → ∞` whenever `0 < P + N`. -/
theorem tendsto_orbitBlockEnd_atTop {N P : ℕ} (hPN : 0 < P + N) :
    Tendsto (orbitBlockEnd N P) atTop atTop :=
  tendsto_atTop_mono (fun i ↦ le_trans (id_le_orbitBlockStart hPN i)
    (orbitBlockStart_le_orbitBlockEnd N P i)) tendsto_id

end BlockSchedule

/-! ### Orbit-block sets `E_β` -/

section OrbitBlockSet

variable {X : Type*} [PseudoMetricSpace X]

/-- Orbit-block shadowing set $E_\beta$ for a binary sequence
$\beta : \mathbb{N} \to \mathrm{Fin}\,2$: the set of points $x \in X$ whose $j$-th iterate stays
within $\varepsilon / 2$ of $f^{j - a_i}(t_{\beta_i})$ on every controlled block
$a_i \le j \le b_i$. -/
def orbitBlockSet (f : X → X) (t : Fin 2 → X) (ε : ℝ) (N P : ℕ) (β : ℕ → Fin 2) : Set X :=
  {x : X | ∀ i : ℕ, ∀ j ∈ Set.Icc (orbitBlockStart N P i) (orbitBlockEnd N P i),
    dist (f^[j] x) (f^[j - orbitBlockStart N P i] (t (β i))) ≤ ε / 2}

/-- Definitional unfolding of `Papers.arxiv_2305_16168.orbitBlockSet`. -/
lemma orbitBlockSet_def (f : X → X) (t : Fin 2 → X) (ε : ℝ) (N P : ℕ) (β : ℕ → Fin 2) :
    orbitBlockSet f t ε N P β =
      {x : X | ∀ i : ℕ, ∀ j ∈ Set.Icc (orbitBlockStart N P i) (orbitBlockEnd N P i),
        dist (f^[j] x) (f^[j - orbitBlockStart N P i] (t (β i))) ≤ ε / 2} := by
  rfl

/-- Membership characterization for `Papers.arxiv_2305_16168.orbitBlockSet`. -/
@[simp, grind =]
lemma mem_orbitBlockSet_iff {f : X → X} {t : Fin 2 → X} {ε : ℝ} {N P : ℕ} {β : ℕ → Fin 2}
    {x : X} :
    x ∈ orbitBlockSet f t ε N P β ↔
      ∀ i : ℕ, ∀ j ∈ Set.Icc (orbitBlockStart N P i) (orbitBlockEnd N P i),
        dist (f^[j] x) (f^[j - orbitBlockStart N P i] (t (β i))) ≤ ε / 2 := by
  exact Iff.rfl

private lemma false_of_dist_iterate_le_two_mul_eps {f : X → X} {t : Fin 2 → X} {ε : ℝ}
    (hsep : 2 * ε < setDist (forwardOrbit f (t 0)) (forwardOrbit f (t 1)))
    {a b : Fin 2} (hab : a ≠ b) {u v : ℕ}
    (hdist : dist (f^[u] (t a)) (f^[v] (t b)) ≤ 2 * ε) : False := by
  have hu : f^[u] (t a) ∈ forwardOrbit f (t a) := iterate_mem_forwardOrbit f (t a) u
  have hv : f^[v] (t b) ∈ forwardOrbit f (t b) := iterate_mem_forwardOrbit f (t b) v
  fin_cases a <;> fin_cases b
  · exact hab rfl
  · exact absurd (setDist_le_dist hu hv |>.trans hdist) (not_le_of_gt hsep)
  · rw [setDist_comm] at hsep
    exact absurd (setDist_le_dist hu hv |>.trans hdist) (not_le_of_gt hsep)
  · exact hab rfl

/-- Nonemptiness of `Papers.arxiv_2305_16168.orbitBlockSet` from surjectivity of `f` and an
infinite orbit
specification gap witness `N > 0` at tolerance `ε / 2`. -/
theorem nonempty_orbitBlockSet_of_witness {f : X → X} (hsurj : Function.Surjective f)
    (t : Fin 2 → X) {ε : ℝ} {N : ℕ} (hN_pos : 0 < N)
    (hN : ∀ (x : ℕ → X) (a b : ℕ → ℕ), (∀ i : ℕ, a i ≤ b i) →
      (∀ i : ℕ, b i < a (i + 1) ∧ b i + N ≤ a (i + 1)) →
      ∃ p : X, ∀ (i j : ℕ), a i ≤ j → j ≤ b i → dist (f^[j] p) (f^[j] (x i)) < ε / 2)
    (P : ℕ) (β : ℕ → Fin 2) :
    (orbitBlockSet f t ε N P β).Nonempty := by
  let a : ℕ → ℕ := orbitBlockStart N P
  let b : ℕ → ℕ := orbitBlockEnd N P
  choose x hx using fun i : ℕ ↦ hsurj.iterate (a i) (t (β i))
  obtain ⟨p, hp⟩ := hN x a b (orbitBlockStart_le_orbitBlockEnd N P) fun i ↦
    ⟨orbitBlockEnd_lt_orbitBlockStart_succ hN_pos i,
      orbitBlockEnd_add_le_orbitBlockStart_succ N P i⟩
  refine ⟨p, fun i j hj ↦ ?_⟩
  have hstep := hp i j hj.1 hj.2
  have hiter : f^[j] (x i) = f^[j - a i] (t (β i)) := by
    rw [← hx i, ← Function.iterate_add_apply, Nat.sub_add_cancel hj.1]
  rw [hiter] at hstep
  exact hstep.le

/-- Every orbit-block set `Papers.arxiv_2305_16168.orbitBlockSet f t ε N P β` is closed when `f`
is continuous. -/
theorem isClosed_orbitBlockSet {f : X → X} (hf : Continuous f) (t : Fin 2 → X) (ε : ℝ)
    (N P : ℕ) (β : ℕ → Fin 2) :
    IsClosed (orbitBlockSet f t ε N P β) := by
  have heq : orbitBlockSet f t ε N P β =
      ⋂ i : ℕ, ⋂ j ∈ Set.Icc (orbitBlockStart N P i) (orbitBlockEnd N P i),
        (fun x : X ↦ dist (f^[j] x) (f^[j - orbitBlockStart N P i] (t (β i)))) ⁻¹'
          Set.Iic (ε / 2) := by
    ext x
    simp only [mem_orbitBlockSet_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_Iic]
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_biInter fun j _ ↦ ?_
  exact isClosed_Iic.preimage ((hf.iterate j).dist continuous_const)

/-- Distinct binary sequences $\beta \ne \gamma \in 2^\omega$ determine disjoint orbit-block sets
$E_\beta$ and $E_\gamma$ when `2 * ε < setDist (forwardOrbit f (t 0)) (forwardOrbit f (t 1))`. -/
theorem disjoint_orbitBlockSet {f : X → X} {t : Fin 2 → X} {ε : ℝ} {N P : ℕ}
    (hsep : 2 * ε < setDist (forwardOrbit f (t 0)) (forwardOrbit f (t 1)))
    {β γ : ℕ → Fin 2} (hne : β ≠ γ) :
    Disjoint (orbitBlockSet f t ε N P β) (orbitBlockSet f t ε N P γ) := by
  rw [Set.disjoint_left]
  intro p hpβ hpγ
  obtain ⟨i, hi_ne⟩ := Function.ne_iff.mp hne
  have hmem : orbitBlockStart N P i ∈ Set.Icc (orbitBlockStart N P i) (orbitBlockEnd N P i) :=
    ⟨le_rfl, orbitBlockStart_le_orbitBlockEnd N P i⟩
  have h1 := hpβ i (orbitBlockStart N P i) hmem
  have h2 := hpγ i (orbitBlockStart N P i) hmem
  simp only [Nat.sub_self, Function.iterate_zero, id_eq] at h1 h2
  have htri : dist (f^[0] (t (β i))) (f^[0] (t (γ i))) ≤ 2 * ε := by
    have hε : dist (t (β i)) (t (γ i)) ≤ ε := by
      calc dist (t (β i)) (t (γ i))
          ≤ dist (t (β i)) (f^[orbitBlockStart N P i] p) +
              dist (f^[orbitBlockStart N P i] p) (t (γ i)) := dist_triangle _ _ _
        _ = dist (f^[orbitBlockStart N P i] p) (t (β i)) +
              dist (f^[orbitBlockStart N P i] p) (t (γ i)) := by rw [dist_comm]
        _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
        _ = ε := add_halves ε
    have hnn : 0 ≤ ε := by linarith [dist_nonneg (x := t (β i)) (y := t (γ i))]
    simpa only [Function.iterate_zero, id_eq] using hε.trans (by linarith)
  exact false_of_dist_iterate_le_two_mul_eps hsep hi_ne htri

/-- Intersection criterion: assuming each `E_β` is nonempty and `setDist (Orb(t₀)) (Orb(t₁)) > 2ε`,
`E_β ∩ E_γ` is nonempty if and only if `β = γ`. -/
theorem orbitBlockSet_inter_nonempty_iff {f : X → X} {t : Fin 2 → X} {ε : ℝ} {N P : ℕ}
    (hne : ∀ α : ℕ → Fin 2, (orbitBlockSet f t ε N P α).Nonempty)
    (hsep : 2 * ε < setDist (forwardOrbit f (t 0)) (forwardOrbit f (t 1)))
    {β γ : ℕ → Fin 2} :
    (orbitBlockSet f t ε N P β ∩ orbitBlockSet f t ε N P γ).Nonempty ↔ β = γ := by
  constructor
  · intro ⟨p, hpβ, hpγ⟩
    by_contra hne_seq
    exact Set.disjoint_left.mp (disjoint_orbitBlockSet hsep hne_seq) hpβ hpγ
  · rintro rfl
    rw [Set.inter_self]
    exact hne β

/-- If `β : ℕ → Fin 2` is not periodic under `Dynamics.oneSidedShift` and
`2 * ε < setDist (forwardOrbit f (t 0)) (forwardOrbit f (t 1))`, then `orbitBlockSet f t ε N P β`
contains no periodic points of `f`. -/
theorem disjoint_orbitBlockSet_periodicPts {f : X → X} {t : Fin 2 → X} {ε : ℝ} {N P : ℕ}
    (hsep : 2 * ε < setDist (forwardOrbit f (t 0)) (forwardOrbit f (t 1)))
    {β : ℕ → Fin 2} (hβ_nper : β ∉ Function.periodicPts (oneSidedShift (A := Fin 2))) :
    Disjoint (orbitBlockSet f t ε N P β) (Function.periodicPts f) := by
  rw [Set.disjoint_left]
  intro q hq ⟨K, hK_pos, hK_per⟩
  apply hβ_nper
  refine ⟨K, hK_pos, ?_⟩
  rw [isPeriodicPt_oneSidedShift_iff_periodic]
  intro i
  by_contra hne_val
  let L : ℕ := orbitBlockStart N P K
  have hper_L : Function.IsPeriodicPt f L q := by
    have hdvd : K ∣ L := ⟨P + N, rfl⟩
    exact hK_per.trans_dvd hdvd
  have hmem_Ki : orbitBlockStart N P (K + i) ∈
      Set.Icc (orbitBlockStart N P (K + i)) (orbitBlockEnd N P (K + i)) :=
    ⟨le_rfl, orbitBlockStart_le_orbitBlockEnd N P (K + i)⟩
  have hmem_i : orbitBlockStart N P i ∈
      Set.Icc (orbitBlockStart N P i) (orbitBlockEnd N P i) :=
    ⟨le_rfl, orbitBlockStart_le_orbitBlockEnd N P i⟩
  have h1 := hq (K + i) (orbitBlockStart N P (K + i)) hmem_Ki
  have h2 := hq i (orbitBlockStart N P i) hmem_i
  simp only [Nat.sub_self, Function.iterate_zero, id_eq] at h1 h2
  have hiter_eq : f^[orbitBlockStart N P (K + i)] q = f^[orbitBlockStart N P i] q := by
    rw [orbitBlockStart_add N P K i, add_comm, Function.iterate_add_apply, hper_L.eq]
  rw [hiter_eq] at h1
  have htri : dist (f^[0] (t (β (i + K)))) (f^[0] (t (β i))) ≤ 2 * ε := by
    have hε : dist (t (β (K + i))) (t (β i)) ≤ ε := by
      calc dist (t (β (K + i))) (t (β i))
          ≤ dist (t (β (K + i))) (f^[orbitBlockStart N P i] q) +
              dist (f^[orbitBlockStart N P i] q) (t (β i)) := dist_triangle _ _ _
        _ = dist (f^[orbitBlockStart N P i] q) (t (β (K + i))) +
              dist (f^[orbitBlockStart N P i] q) (t (β i)) := by rw [dist_comm]
        _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
        _ = ε := add_halves ε
    have hnn : 0 ≤ ε := by linarith [dist_nonneg (x := t (β (K + i))) (y := t (β i))]
    simpa only [Function.iterate_zero, id_eq, add_comm i K] using hε.trans (by linarith)
  exact false_of_dist_iterate_le_two_mul_eps hsep hne_val htri

/-- Prime-period formulation of `Papers.arxiv_2305_16168.disjoint_orbitBlockSet_periodicPts`:
if `β` admits no prime period under `Dynamics.oneSidedShift` and
`2 * ε < setDist (forwardOrbit f (t 0)) (forwardOrbit f (t 1))`, then no point in
`orbitBlockSet f t ε N P β` has a prime period under `f`. -/
theorem not_hasPrimePeriod_of_mem_orbitBlockSet {f : X → X} {t : Fin 2 → X} {ε : ℝ} {N P : ℕ}
    (hsep : 2 * ε < setDist (forwardOrbit f (t 0)) (forwardOrbit f (t 1)))
    {β : ℕ → Fin 2} (hβ_nper : ∀ p : ℕ, ¬ HasPrimePeriod (oneSidedShift (A := Fin 2)) β p)
    {q : X} (hq : q ∈ orbitBlockSet f t ε N P β) (K : ℕ) :
    ¬ HasPrimePeriod f q K := by
  have hβ_mem : β ∉ Function.periodicPts (oneSidedShift (A := Fin 2)) := by
    rw [mem_periodicPts_iff_exists_hasPrimePeriod]
    push Not
    exact hβ_nper
  have hq_mem : q ∉ Function.periodicPts f :=
    Set.disjoint_left.mp (disjoint_orbitBlockSet_periodicPts hsep hβ_mem) hq
  rw [mem_periodicPts_iff_exists_hasPrimePeriod] at hq_mem
  push Not at hq_mem
  exact hq_mem K

/-- Shift equivariance of orbit-block sets: if `q ∈ orbitBlockSet f t ε N P β`, then
`f^[orbitBlockStart N P k] q ∈ orbitBlockSet f t ε N P ((oneSidedShift (A := Fin 2))^[k] β)`. -/
theorem iterate_orbitBlockStart_mem_orbitBlockSet {f : X → X} {t : Fin 2 → X} {ε : ℝ}
    {N P : ℕ} {β : ℕ → Fin 2} {q : X} (hq : q ∈ orbitBlockSet f t ε N P β) (k : ℕ) :
    f^[orbitBlockStart N P k] q ∈
      orbitBlockSet f t ε N P ((oneSidedShift (A := Fin 2))^[k] β) := by
  intro i j hj
  rw [← Function.iterate_add_apply, oneSidedShift_iterate_apply]
  have hj_mem : j + orbitBlockStart N P k ∈
      Set.Icc (orbitBlockStart N P (i + k)) (orbitBlockEnd N P (i + k)) := by
    rw [orbitBlockStart_add N P i k, orbitBlockEnd_add N P i k]
    exact ⟨Nat.add_le_add_right hj.1 _, Nat.add_le_add_right hj.2 _⟩
  have hstep := hq (i + k) (j + orbitBlockStart N P k) hj_mem
  have hsub : j + orbitBlockStart N P k - orbitBlockStart N P (i + k) =
      j - orbitBlockStart N P i := by
    rw [orbitBlockStart_add N P i k]
    omega
  rwa [hsub] at hstep

end OrbitBlockSet

/-! ### Orbit-saturated sets `G_β`, `H'_β`, and `H_β` -/

section OmegaOrbitBlockSets

variable {X : Type*} [PseudoMetricSpace X]

/-- Forward orbit saturation $G_\beta = \bigcup_{i \in \mathbb{N}} f^i(E_\beta)$ of
`Papers.arxiv_2305_16168.orbitBlockSet f t ε N P β`. -/
def orbitBlockOrbit (f : X → X) (t : Fin 2 → X) (ε : ℝ) (N P : ℕ) (β : ℕ → Fin 2) : Set X :=
  ⋃ i : ℕ, f^[i] '' orbitBlockSet f t ε N P β

/-- Definitional unfolding of `Papers.arxiv_2305_16168.orbitBlockOrbit`. -/
lemma orbitBlockOrbit_def (f : X → X) (t : Fin 2 → X) (ε : ℝ) (N P : ℕ) (β : ℕ → Fin 2) :
    orbitBlockOrbit f t ε N P β = ⋃ i : ℕ, f^[i] '' orbitBlockSet f t ε N P β := by
  rfl

/-- Membership characterization for `Papers.arxiv_2305_16168.orbitBlockOrbit`. -/
@[simp, grind =]
lemma mem_orbitBlockOrbit_iff {f : X → X} {t : Fin 2 → X} {ε : ℝ} {N P : ℕ} {β : ℕ → Fin 2}
    {x : X} :
    x ∈ orbitBlockOrbit f t ε N P β ↔
      ∃ i : ℕ, ∃ e ∈ orbitBlockSet f t ε N P β, f^[i] e = x := by
  simp only [orbitBlockOrbit_def, Set.mem_iUnion, Set.mem_image]

/-- Union of orbit-saturated block sets over the symbolic $\omega$-limit set:
$H'_\beta = \bigcup_{\alpha \in \omega_\sigma(\beta)} G_\alpha$. -/
def omegaOrbitBlockSet (f : X → X) (t : Fin 2 → X) (ε : ℝ) (N P : ℕ) (β : ℕ → Fin 2) : Set X :=
  ⋃ α ∈ discreteOmegaLimit (oneSidedShift (A := Fin 2)) β, orbitBlockOrbit f t ε N P α

/-- Definitional unfolding of `Papers.arxiv_2305_16168.omegaOrbitBlockSet`. -/
lemma omegaOrbitBlockSet_def (f : X → X) (t : Fin 2 → X) (ε : ℝ) (N P : ℕ) (β : ℕ → Fin 2) :
    omegaOrbitBlockSet f t ε N P β =
      ⋃ α ∈ discreteOmegaLimit (oneSidedShift (A := Fin 2)) β,
        orbitBlockOrbit f t ε N P α := by
  rfl

/-- Membership characterization for `Papers.arxiv_2305_16168.omegaOrbitBlockSet`. -/
@[simp, grind =]
lemma mem_omegaOrbitBlockSet_iff {f : X → X} {t : Fin 2 → X} {ε : ℝ} {N P : ℕ}
    {β : ℕ → Fin 2} {x : X} :
    x ∈ omegaOrbitBlockSet f t ε N P β ↔
      ∃ α ∈ discreteOmegaLimit (oneSidedShift (A := Fin 2)) β,
        x ∈ orbitBlockOrbit f t ε N P α := by
  simp only [omegaOrbitBlockSet_def, Set.mem_iUnion, exists_prop]

/-- Closure $H_\beta = \overline{H'_\beta}$ of `Papers.arxiv_2305_16168.omegaOrbitBlockSet`. -/
def closureOmegaOrbitBlockSet (f : X → X) (t : Fin 2 → X) (ε : ℝ) (N P : ℕ)
    (β : ℕ → Fin 2) : Set X :=
  closure (omegaOrbitBlockSet f t ε N P β)

/-- Definitional unfolding of `Papers.arxiv_2305_16168.closureOmegaOrbitBlockSet`. -/
lemma closureOmegaOrbitBlockSet_def (f : X → X) (t : Fin 2 → X) (ε : ℝ) (N P : ℕ)
    (β : ℕ → Fin 2) :
    closureOmegaOrbitBlockSet f t ε N P β = closure (omegaOrbitBlockSet f t ε N P β) := by
  rfl

/-- Inclusion $E_\beta \subseteq G_\beta$. -/
theorem orbitBlockSet_subset_orbitBlockOrbit (f : X → X) (t : Fin 2 → X) (ε : ℝ) (N P : ℕ)
    (β : ℕ → Fin 2) :
    orbitBlockSet f t ε N P β ⊆ orbitBlockOrbit f t ε N P β := fun _ hx ↦
  mem_orbitBlockOrbit_iff.mpr ⟨0, _, hx, rfl⟩

/-- Inclusion $H'_\beta \subseteq H_\beta$. -/
theorem omegaOrbitBlockSet_subset_closureOmegaOrbitBlockSet (f : X → X) (t : Fin 2 → X) (ε : ℝ)
    (N P : ℕ) (β : ℕ → Fin 2) :
    omegaOrbitBlockSet f t ε N P β ⊆ closureOmegaOrbitBlockSet f t ε N P β :=
  subset_closure

/-- Closedness of $H_\beta$. -/
theorem isClosed_closureOmegaOrbitBlockSet (f : X → X) (t : Fin 2 → X) (ε : ℝ) (N P : ℕ)
    (β : ℕ → Fin 2) :
    IsClosed (closureOmegaOrbitBlockSet f t ε N P β) :=
  isClosed_closure

/-- Forward invariance of $G_\beta$ under `f`. -/
theorem mapsTo_orbitBlockOrbit (f : X → X) (t : Fin 2 → X) (ε : ℝ) (N P : ℕ) (β : ℕ → Fin 2) :
    Set.MapsTo f (orbitBlockOrbit f t ε N P β) (orbitBlockOrbit f t ε N P β) := by
  intro x hx
  obtain ⟨i, e, he, rfl⟩ := mem_orbitBlockOrbit_iff.mp hx
  exact mem_orbitBlockOrbit_iff.mpr ⟨i + 1, e, he, Function.iterate_succ_apply' f i e⟩

/-- Forward invariance of $H'_\beta$ under `f`. -/
theorem mapsTo_omegaOrbitBlockSet (f : X → X) (t : Fin 2 → X) (ε : ℝ) (N P : ℕ)
    (β : ℕ → Fin 2) :
    Set.MapsTo f (omegaOrbitBlockSet f t ε N P β) (omegaOrbitBlockSet f t ε N P β) := by
  intro x hx
  obtain ⟨α, hα, hxG⟩ := mem_omegaOrbitBlockSet_iff.mp hx
  exact mem_omegaOrbitBlockSet_iff.mpr ⟨α, hα, mapsTo_orbitBlockOrbit f t ε N P α hxG⟩

/-- Under continuous `f`, the closure $H_\beta$ is forward invariant under `f`. -/
theorem mapsTo_closureOmegaOrbitBlockSet {f : X → X} (hf : Continuous f) (t : Fin 2 → X) (ε : ℝ)
    (N P : ℕ) (β : ℕ → Fin 2) :
    Set.MapsTo f (closureOmegaOrbitBlockSet f t ε N P β)
      (closureOmegaOrbitBlockSet f t ε N P β) :=
  (mapsTo_omegaOrbitBlockSet f t ε N P β).closure hf

/-- Whenever every $E_\alpha$ is nonempty, $H_\beta$ is nonempty for every $\beta \in 2^\omega$
(because $2^\omega$ is compact, so $\omega_\sigma(\beta) \ne \emptyset$). -/
theorem nonempty_closureOmegaOrbitBlockSet {f : X → X} {t : Fin 2 → X} {ε : ℝ} {N P : ℕ}
    (hne : ∀ α : ℕ → Fin 2, (orbitBlockSet f t ε N P α).Nonempty) (β : ℕ → Fin 2) :
    (closureOmegaOrbitBlockSet f t ε N P β).Nonempty := by
  obtain ⟨α, hα⟩ := nonempty_discreteOmegaLimit_of_compact (oneSidedShift (A := Fin 2)) β
  obtain ⟨x, hx⟩ := hne α
  exact ⟨x, subset_closure (mem_omegaOrbitBlockSet_iff.mpr
    ⟨α, hα, orbitBlockSet_subset_orbitBlockOrbit f t ε N P α hx⟩)⟩

/-- If $\omega_\sigma(\beta)$ is uncountable, each $E_\alpha$ is nonempty, and
`2 * ε < setDist (forwardOrbit f (t 0)) (forwardOrbit f (t 1))`, then $H'_\beta$ is uncountable. -/
theorem not_countable_omegaOrbitBlockSet {f : X → X} {t : Fin 2 → X} {ε : ℝ} {N P : ℕ}
    (hne : ∀ α : ℕ → Fin 2, (orbitBlockSet f t ε N P α).Nonempty)
    (hsep : 2 * ε < setDist (forwardOrbit f (t 0)) (forwardOrbit f (t 1)))
    {β : ℕ → Fin 2}
    (hβ_unc : ¬ (discreteOmegaLimit (oneSidedShift (A := Fin 2)) β).Countable) :
    ¬ (omegaOrbitBlockSet f t ε N P β).Countable := by
  classical
  choose pick hpick using hne
  have hmaps : Set.MapsTo pick (discreteOmegaLimit (oneSidedShift (A := Fin 2)) β)
      (omegaOrbitBlockSet f t ε N P β) := fun α hα ↦
    mem_omegaOrbitBlockSet_iff.mpr
      ⟨α, hα, orbitBlockSet_subset_orbitBlockOrbit f t ε N P α (hpick α)⟩
  have hinj : Set.InjOn pick (discreteOmegaLimit (oneSidedShift (A := Fin 2)) β) := by
    intro α₁ _ α₂ _ heq
    by_contra hne_seq
    exact Set.disjoint_left.mp (disjoint_orbitBlockSet hsep hne_seq) (hpick α₁)
      (heq ▸ hpick α₂)
  intro hcnt
  exact hβ_unc (hmaps.countable_of_injOn hinj hcnt)

/-- If $\omega_\sigma(\beta)$ is uncountable, each $E_\alpha$ is nonempty, and
`2 * ε < setDist (forwardOrbit f (t 0)) (forwardOrbit f (t 1))`, then $H_\beta$ is uncountable. -/
theorem not_countable_closureOmegaOrbitBlockSet {f : X → X} {t : Fin 2 → X} {ε : ℝ} {N P : ℕ}
    (hne : ∀ α : ℕ → Fin 2, (orbitBlockSet f t ε N P α).Nonempty)
    (hsep : 2 * ε < setDist (forwardOrbit f (t 0)) (forwardOrbit f (t 1)))
    {β : ℕ → Fin 2}
    (hβ_unc : ¬ (discreteOmegaLimit (oneSidedShift (A := Fin 2)) β).Countable) :
    ¬ (closureOmegaOrbitBlockSet f t ε N P β).Countable := fun hcnt ↦
  not_countable_omegaOrbitBlockSet hne hsep hβ_unc
    (hcnt.mono (omegaOrbitBlockSet_subset_closureOmegaOrbitBlockSet f t ε N P β))

private lemma exists_ne_le_of_notMem_forwardOrbitClosure {β χ : ℕ → Fin 2}
    (hnot : β ∉ forwardOrbitClosure (oneSidedShift (A := Fin 2)) χ) :
    ∃ r : ℕ, ∀ δ ∈ forwardOrbitClosure (oneSidedShift (A := Fin 2)) χ,
      ∃ i ≤ r, β i ≠ δ i := by
  let _ : MetricSpace (ℕ → Fin 2) := oneSidedShiftMetricSpace (Fin 2)
  have hcl : IsClosed (forwardOrbitClosure (oneSidedShift (A := Fin 2)) χ) :=
    isClosed_forwardOrbitClosure _ _
  obtain ⟨n, hdisj⟩ := PiNat.exists_disjoint_cylinder hcl hnot
  refine ⟨n, fun δ hδ ↦ ?_⟩
  have hnot_cyl : δ ∉ PiNat.cylinder β (n + 1) := fun hmem ↦
    Set.disjoint_left.mp hdisj hδ (PiNat.cylinder_anti β (Nat.le_succ n) hmem)
  rw [PiNat.mem_cylinder_iff] at hnot_cyl
  push Not at hnot_cyl
  obtain ⟨i, hi_lt, hi_ne⟩ := hnot_cyl
  exact ⟨i, Nat.lt_succ_iff.mp hi_lt, hi_ne.symm⟩

/-- If $\beta, \chi \in 2^\omega$ satisfy $\beta \notin \overline{\mathrm{Orb}_\sigma(\chi)}$, then
$E_\beta \cap H_\chi = \emptyset$ (assuming `Continuous f`, `0 < N < P`, `0 < ε`, and
`2 * ε < setDist (forwardOrbit f (t 0)) (forwardOrbit f (t 1))`). -/
theorem disjoint_orbitBlockSet_closureOmegaOrbitBlockSet {f : X → X} (hf : Continuous f)
    {t : Fin 2 → X} {ε : ℝ} {N P : ℕ} (hN : 0 < N) (hNP : N < P) (hε : 0 < ε)
    (hsep : 2 * ε < setDist (forwardOrbit f (t 0)) (forwardOrbit f (t 1)))
    {β χ : ℕ → Fin 2} (hnot : β ∉ forwardOrbitClosure (oneSidedShift (A := Fin 2)) χ) :
    Disjoint (orbitBlockSet f t ε N P β) (closureOmegaOrbitBlockSet f t ε N P χ) := by
  rw [Set.disjoint_left]
  intro z hzE hzH
  obtain ⟨r, hr⟩ := exists_ne_le_of_notMem_forwardOrbitClosure hnot
  let W : Set X := ⋂ j ∈ Finset.range (orbitBlockEnd N P r + 1),
    (f^[j]) ⁻¹' Metric.ball (f^[j] z) (ε / 2)
  have hW_open : IsOpen W := isOpen_biInter_finset fun j _ ↦
    Metric.isOpen_ball.preimage (hf.iterate j)
  have hzW : z ∈ W := by
    simp only [W, Set.mem_iInter, Finset.mem_range, Set.mem_preimage]
    intro j _
    exact Metric.mem_ball_self (half_pos hε)
  obtain ⟨z', hz'W, hz'H⟩ := mem_closure_iff.mp hzH W hW_open hzW
  have hz'W' : ∀ j ≤ orbitBlockEnd N P r, dist (f^[j] z') (f^[j] z) < ε / 2 := fun j hj ↦ by
    simp only [W, Set.mem_iInter, Finset.mem_range, Set.mem_preimage, Metric.mem_ball] at hz'W
    exact hz'W j (Nat.lt_succ_of_le hj)
  obtain ⟨α, hα_om, hz'G⟩ := mem_omegaOrbitBlockSet_iff.mp hz'H
  obtain ⟨v, e, he, rfl⟩ := mem_orbitBlockOrbit_iff.mp hz'G
  have hPN : 0 < P + N := by omega
  let m : ℕ := v / (P + N)
  let u : ℕ := v % (P + N)
  have hv_eq : v = u + orbitBlockStart N P m := by
    dsimp only [u, m, orbitBlockStart]
    rw [Nat.add_comm, Nat.mul_comm]
    exact (Nat.div_add_mod v (P + N)).symm
  have hu_lt : u < P + N := Nat.mod_lt v hPN
  let e' : X := f^[orbitBlockStart N P m] e
  let α' : ℕ → Fin 2 := (oneSidedShift (A := Fin 2))^[m] α
  have he' : e' ∈ orbitBlockSet f t ε N P α' :=
    iterate_orbitBlockStart_mem_orbitBlockSet he m
  have hα'_om : α' ∈ discreteOmegaLimit (oneSidedShift (A := Fin 2)) χ :=
    iterate_mem_discreteOmegaLimit continuous_oneSidedShift hα_om m
  have hα'_cl : α' ∈ forwardOrbitClosure (oneSidedShift (A := Fin 2)) χ :=
    discreteOmegaLimit_subset_forwardOrbitClosure (oneSidedShift (A := Fin 2)) χ hα'_om
  have hiter_z' : f^[v] e = f^[u] e' := by
    rw [hv_eq, Function.iterate_add_apply]
  rw [hiter_z'] at hz'W'
  by_cases huP : u ≤ P
  · obtain ⟨i, hir, hi_ne⟩ := hr α' hα'_cl
    have hbi_le_br : orbitBlockEnd N P i ≤ orbitBlockEnd N P r := orbitBlockEnd_mono hir
    have hai_u_le : orbitBlockStart N P i + u ≤ orbitBlockEnd N P i := by
      rw [orbitBlockEnd_def]
      exact Nat.add_le_add_left huP _
    have hai_u_mem : orbitBlockStart N P i + u ∈
        Set.Icc (orbitBlockStart N P i) (orbitBlockEnd N P i) :=
      ⟨Nat.le_add_right _ _, hai_u_le⟩
    have hai_mem : orbitBlockStart N P i ∈
        Set.Icc (orbitBlockStart N P i) (orbitBlockEnd N P i) :=
      ⟨le_rfl, orbitBlockStart_le_orbitBlockEnd N P i⟩
    have h1 : dist (f^[orbitBlockStart N P i] (f^[u] e')) (f^[u] (t (α' i))) ≤ ε / 2 := by
      have hstep := he' i (orbitBlockStart N P i + u) hai_u_mem
      have hsub : orbitBlockStart N P i + u - orbitBlockStart N P i = u := by omega
      rw [hsub, Function.iterate_add_apply] at hstep
      exact hstep
    have h2 : dist (f^[orbitBlockStart N P i] (f^[u] e')) (f^[orbitBlockStart N P i] z) < ε / 2 :=
      hz'W' (orbitBlockStart N P i) (le_trans (orbitBlockStart_le_orbitBlockEnd N P i) hbi_le_br)
    have h3 : dist (f^[orbitBlockStart N P i] z) (t (β i)) ≤ ε / 2 := by
      simpa only [Nat.sub_self, Function.iterate_zero, id_eq] using
        hzE i (orbitBlockStart N P i) hai_mem
    have htri : dist (f^[u] (t (α' i))) (f^[0] (t (β i))) ≤ 2 * ε := by
      have hlt : dist (f^[u] (t (α' i))) (t (β i)) < 2 * ε := by
        calc dist (f^[u] (t (α' i))) (t (β i))
            ≤ dist (f^[u] (t (α' i))) (f^[orbitBlockStart N P i] (f^[u] e')) +
                dist (f^[orbitBlockStart N P i] (f^[u] e')) (t (β i)) := dist_triangle _ _ _
          _ ≤ dist (f^[u] (t (α' i))) (f^[orbitBlockStart N P i] (f^[u] e')) +
                (dist (f^[orbitBlockStart N P i] (f^[u] e')) (f^[orbitBlockStart N P i] z) +
                  dist (f^[orbitBlockStart N P i] z) (t (β i))) :=
              add_le_add le_rfl (dist_triangle _ _ _)
          _ < ε / 2 + (ε / 2 + ε / 2) := by
              rw [dist_comm (f^[u] (t (α' i)))]
              linarith
          _ < 2 * ε := by linarith
      simpa only [Function.iterate_zero, id_eq] using hlt.le
    exact false_of_dist_iterate_le_two_mul_eps hsep hi_ne.symm htri
  · let y : ℕ := P + N - u
    have hy_lt_N : y < N := by omega
    have hy_le_P : y ≤ P := le_trans hy_lt_N.le hNP.le
    let δ : ℕ → Fin 2 := oneSidedShift (A := Fin 2) α'
    have hδ_cl : δ ∈ forwardOrbitClosure (oneSidedShift (A := Fin 2)) χ :=
      mapsTo_forwardOrbitClosure continuous_oneSidedShift χ hα'_cl
    obtain ⟨i, hir, hi_ne⟩ := hr δ hδ_cl
    have hbi_le_br : orbitBlockEnd N P i ≤ orbitBlockEnd N P r := orbitBlockEnd_mono hir
    have hyu_eq : y + u = orbitBlockStart N P 1 := by
      dsimp only [y, orbitBlockStart]
      omega
    have hfy_e' : f^[y] (f^[u] e') ∈ orbitBlockSet f t ε N P δ := by
      rw [← Function.iterate_add_apply, hyu_eq]
      simpa only [Function.iterate_one] using iterate_orbitBlockStart_mem_orbitBlockSet he' 1
    have hai_mem : orbitBlockStart N P i ∈
        Set.Icc (orbitBlockStart N P i) (orbitBlockEnd N P i) :=
      ⟨le_rfl, orbitBlockStart_le_orbitBlockEnd N P i⟩
    have hai_y_le : orbitBlockStart N P i + y ≤ orbitBlockEnd N P i := by
      rw [orbitBlockEnd_def]
      exact Nat.add_le_add_left hy_le_P _
    have hai_y_mem : orbitBlockStart N P i + y ∈
        Set.Icc (orbitBlockStart N P i) (orbitBlockEnd N P i) :=
      ⟨Nat.le_add_right _ _, hai_y_le⟩
    have h1 : dist (f^[orbitBlockStart N P i + y] (f^[u] e')) (t (δ i)) ≤ ε / 2 := by
      have hstep := hfy_e' i (orbitBlockStart N P i) hai_mem
      simpa only [Nat.sub_self, Function.iterate_zero, id_eq, ← Function.iterate_add_apply,
        Nat.add_assoc] using hstep
    have h2 : dist (f^[orbitBlockStart N P i + y] (f^[u] e'))
        (f^[orbitBlockStart N P i + y] z) < ε / 2 :=
      hz'W' (orbitBlockStart N P i + y) (le_trans hai_y_le hbi_le_br)
    have h3 : dist (f^[orbitBlockStart N P i + y] z) (f^[y] (t (β i))) ≤ ε / 2 := by
      have hstep := hzE i (orbitBlockStart N P i + y) hai_y_mem
      have hsub : orbitBlockStart N P i + y - orbitBlockStart N P i = y := by omega
      rwa [hsub] at hstep
    have htri : dist (f^[0] (t (δ i))) (f^[y] (t (β i))) ≤ 2 * ε := by
      have hlt : dist (t (δ i)) (f^[y] (t (β i))) < 2 * ε := by
        calc dist (t (δ i)) (f^[y] (t (β i)))
            ≤ dist (t (δ i)) (f^[orbitBlockStart N P i + y] (f^[u] e')) +
                dist (f^[orbitBlockStart N P i + y] (f^[u] e')) (f^[y] (t (β i))) :=
              dist_triangle _ _ _
          _ ≤ dist (t (δ i)) (f^[orbitBlockStart N P i + y] (f^[u] e')) +
                (dist (f^[orbitBlockStart N P i + y] (f^[u] e'))
                    (f^[orbitBlockStart N P i + y] z) +
                  dist (f^[orbitBlockStart N P i + y] z) (f^[y] (t (β i)))) :=
              add_le_add le_rfl (dist_triangle _ _ _)
          _ < ε / 2 + (ε / 2 + ε / 2) := by
              rw [dist_comm (t (δ i))]
              linarith
          _ < 2 * ε := by linarith
      simpa only [Function.iterate_zero, id_eq] using hlt.le
    exact false_of_dist_iterate_le_two_mul_eps hsep hi_ne.symm htri

end OmegaOrbitBlockSets

end Papers.arxiv_2305_16168
