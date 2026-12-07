module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thiago Cavalheiro, Alexandre Santana, João
   Cossich, "The chain control set of discrete-time linear system on the affine two-dimensional
   Lie group", arXiv:2304.08705 (v1), https://arxiv.org/abs/2304.08705. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08705.ChainControlCollar
public import Papers.arxiv_2304_08705.ContractivePosControlSets
public import Papers.arxiv_2304_08705.ContractiveNegControlSets
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Ring.Parity

/-!
# Contractive Chain Control Sets on $\mathrm{Aff}(2,\mathbb{R})_+$

This module formalizes Section 4 of Cavalheiro, Santana, and Cossich (`arXiv:2304.08705v4`),
determining the unique chain control set of the fiber-preserving discrete-time linear system
$f_u(x, y) = (x, a(x - 1) + d y + g(u) x)$ on $\mathrm{Aff}(2,\mathbb{R})_+ \cong \mathbb{R}_+
\times \mathbb{R}$ in the contractive regimes $0 < d < 1$ and $-1 < d < 0$, building on the
boundary curves, Lipschitz bounds, section walks, and collar barriers in `ChainControlCollar`
and the fiber control sets in `ContractivePosControlSets` and `ContractiveNegControlSets`. All
results are proved under standard Lean axioms.

## Main declarations

- `contractivePosChainSet`, `contractivePosChainSet_eq_iUnion`: candidate chain control set
  $E = \bigcup_{x > 0} D_x$ for $0 < d < 1$.
- `contractiveNegChainSet`, `contractiveNegChainSet_eq_iUnion`: candidate chain control set
  $E = \bigcup_{x > 0} D_x$ for $-1 < d < 0$.
- `isChainControlSet_contractivePosChainSet`, `eq_contractivePosChainSet_of_isChainControlSet`,
  `isChainControlSet_iUnion_contractivePosControlSet`: existence and uniqueness of the chain
  control set for $0 < d < 1$ (Proposition 11).
- `isChainControlSet_contractiveNegChainSet`, `eq_contractiveNegChainSet_of_isChainControlSet`,
  `isChainControlSet_iUnion_contractiveNegControlSet`: existence and uniqueness of the chain
  control set for $-1 < d < 0$ (Proposition 12).
- `figure2_example_chainControlSet`: concrete instantiation for $a = -1/2 < 0$, $d = 1/2$,
  $U = [-1, 1]$, and $g(u) = u$ (Figure 2, `img1.jpeg`).
- `contractiveNegChainSet_example`: concrete non-vacuity witness for Proposition 12 at $a = 0$,
  $d = -1/2$, $U = [-1, 1]$, and $g(u) = u$.
-/

public section

namespace Papers.arxiv_2304_08705

/-! ### 1. Chain control set candidates and fiber union identities -/

/-- Candidate chain control set
$E = \{(x, y) \in \mathrm{Aff}(2,\mathbb{R})_+ \mid m(x)/(1 - d) \le y \le M(x)/(1 - d)\}$
for the contractive regime $0 < d < 1$. -/
def contractivePosChainSet {U : Type*} (a d : ℝ) (g : U → ℝ) : Set AffTwoPos :=
  {p | p.2 ∈ Set.Icc (minDrift a g p.1.1 / (1 - d)) (maxDrift a g p.1.1 / (1 - d))}

/-- Definitional unfolding of `contractivePosChainSet`. -/
lemma contractivePosChainSet_def {U : Type*} (a d : ℝ) (g : U → ℝ) :
    contractivePosChainSet a d g =
      {p | p.2 ∈ Set.Icc (minDrift a g p.1.1 / (1 - d)) (maxDrift a g p.1.1 / (1 - d))} := by rfl

/-- Membership characterization for `contractivePosChainSet`. -/
@[simp, grind =]
lemma mem_contractivePosChainSet_iff {U : Type*} (a d : ℝ) (g : U → ℝ) (p : AffTwoPos) :
    p ∈ contractivePosChainSet a d g ↔
      minDrift a g p.1.1 / (1 - d) ≤ p.2 ∧ p.2 ≤ maxDrift a g p.1.1 / (1 - d) := by rfl

/-- Decomposition $E = \bigcup_{x \in \mathbb{R}_+} D_x$ for $0 < d < 1$. -/
theorem contractivePosChainSet_eq_iUnion {U : Type*} (a d : ℝ) (g : U → ℝ) :
    contractivePosChainSet a d g = ⋃ x : PosReal, contractivePosControlSet a d g x := by
  ext p
  simp only [mem_contractivePosChainSet_iff, Set.mem_iUnion, mem_contractivePosControlSet_iff]
  exact ⟨fun hp ↦ ⟨p.1, rfl, hp⟩, fun ⟨_, h1, hp⟩ ↦ h1 ▸ hp⟩

/-- Candidate chain control set
$E = \{(x, y) \in \mathrm{Aff}(2,\mathbb{R})_+ \mid
\frac{d M(x) + m(x)}{1 - d^2} \le y \le \frac{M(x) + d m(x)}{1 - d^2}\}$
for the contractive regime $-1 < d < 0$. -/
def contractiveNegChainSet {U : Type*} (a d : ℝ) (g : U → ℝ) : Set AffTwoPos :=
  {p | p.2 ∈ Set.Icc ((d * maxDrift a g p.1.1 + minDrift a g p.1.1) / (1 - d ^ 2))
    ((maxDrift a g p.1.1 + d * minDrift a g p.1.1) / (1 - d ^ 2))}

/-- Definitional unfolding of `contractiveNegChainSet`. -/
lemma contractiveNegChainSet_def {U : Type*} (a d : ℝ) (g : U → ℝ) :
    contractiveNegChainSet a d g =
      {p | p.2 ∈ Set.Icc ((d * maxDrift a g p.1.1 + minDrift a g p.1.1) / (1 - d ^ 2))
        ((maxDrift a g p.1.1 + d * minDrift a g p.1.1) / (1 - d ^ 2))} := by rfl

/-- Membership characterization for `contractiveNegChainSet`. -/
@[simp, grind =]
lemma mem_contractiveNegChainSet_iff {U : Type*} (a d : ℝ) (g : U → ℝ) (p : AffTwoPos) :
    p ∈ contractiveNegChainSet a d g ↔
      (d * maxDrift a g p.1.1 + minDrift a g p.1.1) / (1 - d ^ 2) ≤ p.2 ∧
      p.2 ≤ (maxDrift a g p.1.1 + d * minDrift a g p.1.1) / (1 - d ^ 2) := by rfl

/-- Decomposition $E = \bigcup_{x \in \mathbb{R}_+} D_x$ for $-1 < d < 0$. -/
theorem contractiveNegChainSet_eq_iUnion {U : Type*} (a d : ℝ) (g : U → ℝ) :
    contractiveNegChainSet a d g = ⋃ x : PosReal, contractiveNegControlSet a d g x := by
  ext p
  simp only [mem_contractiveNegChainSet_iff, Set.mem_iUnion, mem_contractiveNegControlSet_iff]
  exact ⟨fun hp ↦ ⟨p.1, rfl, hp⟩, fun ⟨_, h1, hp⟩ ↦ h1 ▸ hp⟩

/-! ### 2. Shared trajectory, excursion, and collar approximation helpers -/

private theorem dynamics_biTrajectory_affFiberStep_natCast {U : Type*} (a d : ℝ) (hd : d ≠ 0)
    (g : U → ℝ) (x : PosReal) (y : ℝ) (u : ℤ → U) (k : ℕ) :
    Dynamics.biTrajectory (affFiberStep a d hd g) ⟨x, y⟩ u k =
      ⟨x, affFiberSum a d g x.1 u k + d ^ k * y⟩ :=
  biTrajectory_affFiberStep_natCast a d hd g x y u k

private theorem dynamics_biTrajectory_affFiberStep_fst {U : Type*} (a d : ℝ) (hd : d ≠ 0)
    (g : U → ℝ) (p : AffTwoPos) (u : ℤ → U) (T : ℕ) :
    (Dynamics.biTrajectory (affFiberStep a d hd g) p u T).1 = p.1 := by
  rcases p with ⟨x, y⟩
  rw [dynamics_biTrajectory_affFiberStep_natCast]

private lemma fiber_chainControllable_of_contract {U : Type*}
    (f : U → AffTwoPos ≃ AffTwoPos) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (x : PosReal) (y z : ℝ)
    (hstep : ∀ m : ℕ, ∃ w : ℤ → U, ∃ T : ℕ, m ≤ T ∧
      dist (Dynamics.biTrajectory f ⟨x, y⟩ w T) ⟨x, z⟩ ≤ r ^ T * |y - z|) :
    Dynamics.IsChainControllable f ⟨x, y⟩ ⟨x, z⟩ := by
  intro ε hε k _
  let M : ℝ := |y - z| + 1
  have hM : 0 < M := by positivity
  have htendM : Filter.Tendsto (fun N : ℕ ↦ r ^ N * M) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const M
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp htendM ε hε
  obtain ⟨w, T, hTk, hdist⟩ := hstep (max T₀ k)
  refine ⟨1, le_rfl, ![⟨x, y⟩, ⟨x, z⟩], fun _ ↦ w, fun _ ↦ T,
    rfl, rfl, fun _ ↦ le_trans (le_max_right T₀ k) hTk, fun i ↦ ?_⟩
  rw [Fin.eq_zero i]
  dsimp
  have hbound : r ^ T * |y - z| ≤ r ^ T * M :=
    mul_le_mul_of_nonneg_left (by dsimp [M]; linarith) (pow_nonneg hr0 T)
  have hT_lt : r ^ T * M < ε := by
    have h := hT₀ T (le_trans (le_max_left T₀ k) hTk)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hr0 T) hM.le)] at h
  exact lt_of_le_of_lt (hdist.trans hbound) hT_lt

private lemma affine_collar_bounds_of_invariant
    (S d : ℝ) (T : ℕ) (Lb Ub : ℝ) (hLU : Lb ≤ Ub)
    (hinv : ∀ y₀ : ℝ, Lb ≤ y₀ → y₀ ≤ Ub → Lb ≤ S + d ^ T * y₀ ∧ S + d ^ T * y₀ ≤ Ub)
    (y' : ℝ) :
    (Lb ≤ y' → y' ≤ Ub → Lb ≤ S + d ^ T * y' ∧ S + d ^ T * y' ≤ Ub) ∧
    (Ub < y' → S + d ^ T * y' ≤ Ub + |d| ^ T * (y' - Ub) ∧
      Lb - |d| ^ T * (y' - Ub) ≤ S + d ^ T * y') ∧
    (y' < Lb → Lb - |d| ^ T * (Lb - y') ≤ S + d ^ T * y' ∧
      S + d ^ T * y' ≤ Ub + |d| ^ T * (Lb - y')) := by
  have habs_le : -(|d| ^ T) ≤ d ^ T ∧ d ^ T ≤ |d| ^ T := by
    rw [← abs_pow]
    exact ⟨neg_abs_le _, le_abs_self _⟩
  refine ⟨hinv y', fun hgt ↦ ?_, fun hlt ↦ ?_⟩
  · obtain ⟨hU1, hU2⟩ := hinv Ub hLU le_rfl
    have hdiff : 0 ≤ y' - Ub := sub_nonneg.mpr hgt.le
    have heq : S + d ^ T * y' = (S + d ^ T * Ub) + d ^ T * (y' - Ub) := by ring
    exact ⟨by linarith [mul_le_mul_of_nonneg_right habs_le.2 hdiff],
      by linarith [mul_le_mul_of_nonneg_right habs_le.1 hdiff]⟩
  · obtain ⟨hL1, hL2⟩ := hinv Lb le_rfl hLU
    have hdiff : 0 ≤ Lb - y' := sub_nonneg.mpr hlt.le
    have heq : S + d ^ T * y' = (S + d ^ T * Lb) - d ^ T * (Lb - y') := by ring
    exact ⟨by linarith [mul_le_mul_of_nonneg_right habs_le.2 hdiff],
      by linarith [mul_le_mul_of_nonneg_right habs_le.1 hdiff]⟩

private lemma approx_chainControllable_to_collar {U : Type*}
    (f : U → AffTwoPos ≃ AffTwoPos) (E E' : Set AffTwoPos)
    (hf_fst : ∀ (p : AffTwoPos) (u : ℤ → U) (T : ℕ), (Dynamics.biTrajectory f p u T).1 = p.1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {p : AffTwoPos} {u : ℤ → U} (hu : ∀ k : ℤ, Dynamics.biTrajectory f p u k ∈ E')
    (hE_chain : ∀ p' ∈ E', Dynamics.IsChainControllable f p' p)
    (Lb Ub : ℝ) (hLU : Lb ≤ Ub)
    (hmem_strip : ∀ z : AffTwoPos, Lb ≤ z.2 → z.2 ≤ Ub → z.1 = p.1 → z ∈ E)
    (hhi : Ub < p.2 → ∀ T : ℕ,
      (Dynamics.biTrajectory f p u T).2 ≤ Ub + r ^ T * (p.2 - Ub) ∧
        Lb - r ^ T * (p.2 - Ub) ≤ (Dynamics.biTrajectory f p u T).2)
    (hlo : p.2 < Lb → ∀ T : ℕ,
      Lb - r ^ T * (Lb - p.2) ≤ (Dynamics.biTrajectory f p u T).2 ∧
        (Dynamics.biTrajectory f p u T).2 ≤ Ub + r ^ T * (Lb - p.2))
    (hp_out : ¬ (Lb ≤ p.2 ∧ p.2 ≤ Ub))
    (q : AffTwoPos) (hqE : ∀ z ∈ E, Dynamics.IsChainControllable f q z) (hq2 : q.2 = Ub) :
    Dynamics.IsChainControllable f q p := by
  refine isChainControllable_of_approx_set f E hqE fun ε hε _ _ ↦ ?_
  let M : ℝ := |q.2 - p.2| + 1
  have hM : 0 < M := by positivity
  have htendM : Filter.Tendsto (fun N : ℕ ↦ r ^ N * M) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const M
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp htendM ε hε
  have hTdist : r ^ T * M < ε := by
    have h := hT T le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hr0 _) hM.le)] at h
  let p_T := Dynamics.biTrajectory f p u T
  let z_T : AffTwoPos := ⟨p.1, max Lb (min Ub p_T.2)⟩
  refine ⟨p_T, z_T, hmem_strip z_T (le_max_left _ _) (max_le hLU (min_le_left _ _)) rfl, ?_,
    hE_chain p_T (hu T)⟩
  have hpT_eq : p_T = ⟨p.1, p_T.2⟩ :=
    affTwoPos_ext (congrArg Subtype.val (hf_fst p u T)) rfl
  rw [hpT_eq, dist_fiber]
  have hδ_nonneg : 0 ≤ r ^ T * |q.2 - p.2| := mul_nonneg (pow_nonneg hr0 _) (abs_nonneg _)
  have hδ_lt : r ^ T * |q.2 - p.2| < ε :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by dsimp [M]; linarith) (pow_nonneg hr0 _)) hTdist
  have hy_bounds : Lb - r ^ T * |q.2 - p.2| ≤ p_T.2 ∧ p_T.2 ≤ Ub + r ^ T * |q.2 - p.2| := by
    by_cases hgt : Ub < p.2
    · obtain ⟨hb1, hb2⟩ := hhi hgt T
      have hle : r ^ T * (p.2 - Ub) ≤ r ^ T * |q.2 - p.2| := mul_le_mul_of_nonneg_left
        (by rw [hq2, abs_sub_comm, abs_of_pos (sub_pos.mpr hgt)]) (pow_nonneg hr0 _)
      exact ⟨by dsimp [p_T] at hb2 ⊢; linarith, by dsimp [p_T] at hb1 ⊢; linarith⟩
    · push Not at hgt
      have hlt : p.2 < Lb := by
        by_contra hlt'; push Not at hlt'; exact hp_out ⟨hlt', hgt⟩
      obtain ⟨hb1, hb2⟩ := hlo hlt T
      have hle : r ^ T * (Lb - p.2) ≤ r ^ T * |q.2 - p.2| := mul_le_mul_of_nonneg_left
        (by rw [abs_of_pos (by rw [hq2]; linarith : 0 < q.2 - p.2), hq2]; linarith)
        (pow_nonneg hr0 _)
      exact ⟨by dsimp [p_T] at hb1 ⊢; linarith, by dsimp [p_T] at hb2 ⊢; linarith⟩
  have habs_le : |z_T.2 - p_T.2| ≤ r ^ T * |q.2 - p.2| := by
    have h1 : p_T.2 - r ^ T * |q.2 - p.2| ≤ min Ub p_T.2 :=
      le_min (by linarith [hy_bounds.2]) (by linarith)
    have h2 : min Ub p_T.2 ≤ z_T.2 := le_max_right _ _
    have h3 : z_T.2 ≤ p_T.2 + r ^ T * |q.2 - p.2| :=
      max_le (by linarith [hy_bounds.1]) (le_trans (min_le_right _ _) (by linarith))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact lt_of_le_of_lt habs_le hδ_lt

/-! ### 3. Unique chain control set for $0 < d < 1$ (Proposition 11) -/

private lemma pos_boundary_lipschitz {U : Type*} [TopologicalSpace U] [Nonempty U]
    (hUcomp : IsCompact (Set.univ : Set U)) (a d : ℝ) {g : U → ℝ} (hg : Continuous g) :
    ∃ L : ℝ, 0 ≤ L ∧
      (∀ x₁ x₂ : PosReal,
        |maxDrift a g x₁.1 / (1 - d) - maxDrift a g x₂.1 / (1 - d)| ≤ L * |x₁.1 - x₂.1|) ∧
      (∀ x₁ x₂ : PosReal,
        |minDrift a g x₁.1 / (1 - d) - minDrift a g x₂.1 / (1 - d)| ≤ L * |x₁.1 - x₂.1|) := by
  obtain ⟨L₁, hL₁, hLip₁⟩ := exists_lipschitz_linear_drift_comb hUcomp a hg (1 / (1 - d)) 0
  obtain ⟨L₂, hL₂, hLip₂⟩ := exists_lipschitz_linear_drift_comb hUcomp a hg 0 (1 / (1 - d))
  refine ⟨max L₁ L₂, le_trans hL₁ (le_max_left _ _), fun x₁ x₂ ↦ ?_, fun x₁ x₂ ↦ ?_⟩
  · have h := hLip₁ x₁ x₂
    simp only [zero_mul, add_zero, one_div_mul_eq_div] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  · have h := hLip₂ x₁ x₂
    simp only [zero_mul, zero_add, one_div_mul_eq_div] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))

private theorem pos_forward_bounds {U : Type*} [TopologicalSpace U] [Nonempty U]
    (hUcomp : IsCompact (Set.univ : Set U)) (a d : ℝ) (hd0 : 0 < d) (hd1 : d < 1)
    {g : U → ℝ} (hg : Continuous g) (s : PosReal) (y' : ℝ) (u : ℤ → U) (T : ℕ) :
    (minDrift a g s.1 / (1 - d) ≤ y' → y' ≤ maxDrift a g s.1 / (1 - d) →
      minDrift a g s.1 / (1 - d) ≤
        (Dynamics.biTrajectory (affFiberStep a d (ne_of_gt hd0) g) ⟨s, y'⟩ u T).2 ∧
      (Dynamics.biTrajectory (affFiberStep a d (ne_of_gt hd0) g) ⟨s, y'⟩ u T).2 ≤
        maxDrift a g s.1 / (1 - d)) ∧
    (maxDrift a g s.1 / (1 - d) < y' →
      (Dynamics.biTrajectory (affFiberStep a d (ne_of_gt hd0) g) ⟨s, y'⟩ u T).2 ≤
        maxDrift a g s.1 / (1 - d) + d ^ T * (y' - maxDrift a g s.1 / (1 - d)) ∧
      minDrift a g s.1 / (1 - d) - d ^ T * (y' - maxDrift a g s.1 / (1 - d)) ≤
        (Dynamics.biTrajectory (affFiberStep a d (ne_of_gt hd0) g) ⟨s, y'⟩ u T).2) ∧
    (y' < minDrift a g s.1 / (1 - d) →
      minDrift a g s.1 / (1 - d) - d ^ T * (minDrift a g s.1 / (1 - d) - y') ≤
        (Dynamics.biTrajectory (affFiberStep a d (ne_of_gt hd0) g) ⟨s, y'⟩ u T).2 ∧
      (Dynamics.biTrajectory (affFiberStep a d (ne_of_gt hd0) g) ⟨s, y'⟩ u T).2 ≤
        maxDrift a g s.1 / (1 - d) + d ^ T * (minDrift a g s.1 / (1 - d) - y')) := by
  have h1d : 0 < 1 - d := sub_pos.mpr hd1
  have hLU : minDrift a g s.1 / (1 - d) ≤ maxDrift a g s.1 / (1 - d) :=
    div_le_div_of_nonneg_right (minDrift_le_maxDrift hUcomp a hg s.1) h1d.le
  have hinv : ∀ y₀ : ℝ, minDrift a g s.1 / (1 - d) ≤ y₀ → y₀ ≤ maxDrift a g s.1 / (1 - d) →
      minDrift a g s.1 / (1 - d) ≤ affFiberSum a d g s.1 u T + d ^ T * y₀ ∧
        affFiberSum a d g s.1 u T + d ^ T * y₀ ≤ maxDrift a g s.1 / (1 - d) := by
    intro y₀ hlo hhi
    have hmem := contractivePosControlSet_invariant hUcomp a d hd0 hd1 hg s
      (p := ⟨s, y₀⟩) (by rw [mem_contractivePosControlSet_iff]; exact ⟨rfl, hlo, hhi⟩) u T
    rw [dynamics_biTrajectory_affFiberStep_natCast, mem_contractivePosControlSet_iff] at hmem
    exact hmem.2
  rw [dynamics_biTrajectory_affFiberStep_natCast]
  simpa [abs_of_nonneg hd0.le] using affine_collar_bounds_of_invariant (affFiberSum a d g s.1 u T)
    d T (minDrift a g s.1 / (1 - d)) (maxDrift a g s.1 / (1 - d)) hLU hinv y'

private theorem pos_fiber_chainControllable {U : Type*} [TopologicalSpace U] [Nonempty U]
    (hUcomp : IsCompact (Set.univ : Set U)) (hUconn : IsConnected (Set.univ : Set U))
    (a d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) {g : U → ℝ} (hg : Continuous g)
    (x : PosReal) (y z : ℝ)
    (hz : z ∈ Set.Icc (minDrift a g x.1 / (1 - d)) (maxDrift a g x.1 / (1 - d))) :
    Dynamics.IsChainControllable (affFiberStep a d (ne_of_gt hd0) g) ⟨x, y⟩ ⟨x, z⟩ := by
  have h1d : 0 < 1 - d := sub_pos.mpr hd1
  rw [Set.mem_Icc] at hz
  have hdrift_mem : (1 - d) * z ∈ Set.Icc (minDrift a g x.1) (maxDrift a g x.1) :=
    ⟨by rw [div_le_iff₀ h1d] at hz; linarith [hz.1],
     by rw [le_div_iff₀ h1d] at hz; linarith [hz.2]⟩
  rw [← range_drift_eq_Icc hUcomp hUconn a hg x.1] at hdrift_mem
  obtain ⟨α, hα⟩ := hdrift_mem
  dsimp only at hα
  have hz_eq : drift a g α x.1 / (1 - d) = z := by
    rw [hα, mul_div_cancel_left₀ z h1d.ne']
  refine fiber_chainControllable_of_contract (affFiberStep a d (ne_of_gt hd0) g)
    hd0.le hd1 x y z fun m ↦ ⟨fun _ ↦ α, m, le_rfl, ?_⟩
  rw [dynamics_biTrajectory_affFiberStep_natCast, dist_fiber,
    affFiberSum_const a d (ne_of_lt hd1) g x.1 α m]
  have hdiff : ((1 - d ^ m) / (1 - d)) * drift a g α x.1 + d ^ m * y - z = d ^ m * (y - z) := by
    rw [← hz_eq]; field_simp [h1d.ne']; ring
  rw [hdiff, abs_mul, abs_of_nonneg (pow_nonneg hd0.le m)]

private lemma not_isChainControllable_outside_posChainSet
    {U : Type*} [TopologicalSpace U] [Nonempty U]
    (hUcomp : IsCompact (Set.univ : Set U)) (a d : ℝ) (hd0 : 0 < d) (hd1 : d < 1)
    {g : U → ℝ} (hg : Continuous g) {p₀ q : AffTwoPos}
    (hp₀ : minDrift a g p₀.1.1 / (1 - d) ≤ p₀.2 ∧ p₀.2 ≤ maxDrift a g p₀.1.1 / (1 - d))
    (hq : ¬ (minDrift a g q.1.1 / (1 - d) ≤ q.2 ∧ q.2 ≤ maxDrift a g q.1.1 / (1 - d))) :
    ¬ Dynamics.IsChainControllable (affFiberStep a d (ne_of_gt hd0) g) p₀ q := by
  obtain ⟨L, hL, hU_lip, hL_lip⟩ := pos_boundary_lipschitz hUcomp a d hg
  exact not_isChainControllable_outside_collar (affFiberStep a d (ne_of_gt hd0) g)
    (dynamics_biTrajectory_affFiberStep_fst a d (ne_of_gt hd0) g)
    (fun t ↦ minDrift a g t / (1 - d)) (fun t ↦ maxDrift a g t / (1 - d))
    hL hU_lip hL_lip hd0.le hd1
    (fun s y' u T ↦ (pos_forward_bounds hUcomp a d hd0 hd1 hg s y' u T).1)
    (fun s y' u T ↦ (pos_forward_bounds hUcomp a d hd0 hd1 hg s y' u T).2.1)
    (fun s y' u T ↦ (pos_forward_bounds hUcomp a d hd0 hd1 hg s y' u T).2.2)
    hp₀ hq

/-- **Proposition 11**: for $0 < d < 1$ and $h \equiv 1$ over a
compact connected control space $U$, `contractivePosChainSet a d g` is a chain control set of
`affFiberStep a d hd g`. -/
theorem isChainControlSet_contractivePosChainSet {U : Type*} [TopologicalSpace U] [Nonempty U]
    (hUcomp : IsCompact (Set.univ : Set U)) (hUconn : IsConnected (Set.univ : Set U))
    (a d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) {g : U → ℝ} (hg : Continuous g) :
    Dynamics.IsChainControlSet (affFiberStep a d (ne_of_gt hd0) g)
      (contractivePosChainSet a d g) := by
  let hd : d ≠ 0 := ne_of_gt hd0
  let f := affFiberStep a d hd g
  have h1d : 0 < 1 - d := sub_pos.mpr hd1
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨⟨⟨1, zero_lt_one⟩, minDrift a g 1 / (1 - d)⟩, ?_⟩
    rw [mem_contractivePosChainSet_iff]
    exact ⟨le_rfl, div_le_div_of_nonneg_right (minDrift_le_maxDrift hUcomp a hg 1) h1d.le⟩
  · intro p hp
    rw [mem_contractivePosChainSet_iff] at hp
    have hdrift_mem : (1 - d) * p.2 ∈ Set.Icc (minDrift a g p.1.1) (maxDrift a g p.1.1) :=
      ⟨by rw [div_le_iff₀ h1d] at hp; linarith [hp.1],
       by rw [le_div_iff₀ h1d] at hp; linarith [hp.2]⟩
    rw [← range_drift_eq_Icc hUcomp hUconn a hg p.1.1] at hdrift_mem
    obtain ⟨α, hα⟩ := hdrift_mem
    dsimp only at hα
    have hfix : f α p = p := by
      rcases p with ⟨x, y⟩
      dsimp only [f] at hα ⊢
      rw [affFiberStep_apply]
      refine affTwoPos_ext rfl ?_
      have hdrift : a * (x.1 - 1) + g α * x.1 = drift a g α x.1 := by rw [drift_def]; ring
      linarith
    refine ⟨fun _ ↦ α, fun k ↦ ?_⟩
    rw [biTrajectory_eq_of_fixed f hfix k]
    exact hp
  · intro p hp q hq
    rw [mem_contractivePosChainSet_iff] at hp hq
    obtain ⟨_, u_M, _, _, _, huM_drift⟩ := exists_global_extrema_drift hUcomp a hg
    obtain ⟨L, hL, hLip_ub, _⟩ := pos_boundary_lipschitz hUcomp a d hg
    have hper : ∀ (s : PosReal) (m : ℕ), 1 ≤ m →
        Dynamics.biTrajectory f ⟨s, maxDrift a g s.1 / (1 - d)⟩ (fun _ ↦ u_M)
          ((m * 1 : ℕ) : ℤ) = ⟨s, maxDrift a g s.1 / (1 - d)⟩ := by
      intro s m _
      have hfix : f u_M ⟨s, maxDrift a g s.1 / (1 - d)⟩ =
          ⟨s, maxDrift a g s.1 / (1 - d)⟩ := by
        refine affTwoPos_ext (by simp [f, affFiberStep_apply]) ?_
        simp only [f, affFiberStep_apply]
        have hdr := huM_drift s.1 s.2
        rw [drift_def] at hdr
        have hstep : a * (s.1 - 1) + d * (maxDrift a g s.1 / (1 - d)) + g u_M * s.1 =
            ((a + g u_M) * s.1 - a) + d * (maxDrift a g s.1 / (1 - d)) := by ring
        rw [hstep, hdr]
        field_simp [h1d.ne']
        ring
      exact biTrajectory_eq_of_fixed f hfix _
    have h1 := pos_fiber_chainControllable hUcomp hUconn a d hd0 hd1 hg p.1 p.2
      (maxDrift a g p.1.1 / (1 - d))
      ⟨div_le_div_of_nonneg_right (minDrift_le_maxDrift hUcomp a hg p.1.1) h1d.le, le_rfl⟩
    have h2 := isChainControllable_section f (fun t ↦ maxDrift a g t / (1 - d)) hL hLip_ub le_rfl
      (fun _ ↦ u_M) hper p.1 q.1
    have h3 := pos_fiber_chainControllable hUcomp hUconn a d hd0 hd1 hg q.1
      (maxDrift a g q.1.1 / (1 - d)) q.2 hq
    exact (h1.trans h2).trans h3
  · intro E' hsub _ hchain'
    apply Set.Subset.antisymm _ hsub
    intro q hqE'
    by_contra hqE
    rw [mem_contractivePosChainSet_iff] at hqE
    let p₀ : AffTwoPos := ⟨⟨1, zero_lt_one⟩, minDrift a g 1 / (1 - d)⟩
    have hp₀E : minDrift a g p₀.1.1 / (1 - d) ≤ p₀.2 ∧ p₀.2 ≤ maxDrift a g p₀.1.1 / (1 - d) :=
      ⟨le_rfl, div_le_div_of_nonneg_right (minDrift_le_maxDrift hUcomp a hg 1) h1d.le⟩
    exact not_isChainControllable_outside_posChainSet hUcomp a d hd0 hd1 hg
      hp₀E hqE (hchain' p₀ (hsub hp₀E) q hqE')

/-- Uniqueness in **Proposition 11**: for $0 < d < 1$, any chain
control set `E'` of `affFiberStep a d hd g` coincides with `contractivePosChainSet a d g`. -/
theorem eq_contractivePosChainSet_of_isChainControlSet {U : Type*} [TopologicalSpace U] [Nonempty U]
    (hUcomp : IsCompact (Set.univ : Set U)) (hUconn : IsConnected (Set.univ : Set U))
    (a d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) {g : U → ℝ} (hg : Continuous g)
    {E' : Set AffTwoPos}
    (hE' : Dynamics.IsChainControlSet (affFiberStep a d (ne_of_gt hd0) g) E') :
    E' = contractivePosChainSet a d g := by
  have hE := isChainControlSet_contractivePosChainSet hUcomp hUconn a d hd0 hd1 hg
  obtain ⟨p, hpE'⟩ := hE'.1
  have h1d : 0 < 1 - d := sub_pos.mpr hd1
  let q : AffTwoPos := ⟨p.1, maxDrift a g p.1.1 / (1 - d)⟩
  have hqE : q ∈ contractivePosChainSet a d g := by
    rw [mem_contractivePosChainSet_iff]
    exact ⟨div_le_div_of_nonneg_right (minDrift_le_maxDrift hUcomp a hg p.1.1) h1d.le, le_rfl⟩
  by_contra hne
  have hdisj : Disjoint E' (contractivePosChainSet a d g) := by
    by_contra hnd
    exact hne (hE'.eq_of_not_disjoint hE hnd)
  obtain ⟨u, hu⟩ := hE'.2.1 p hpE'
  have hp_not_E : ¬ (minDrift a g p.1.1 / (1 - d) ≤ p.2 ∧
      p.2 ≤ maxDrift a g p.1.1 / (1 - d)) := fun hpE ↦
    Set.disjoint_left.mp hdisj hpE' hpE
  have hqp : Dynamics.IsChainControllable (affFiberStep a d (ne_of_gt hd0) g) q p := by
    refine approx_chainControllable_to_collar (affFiberStep a d (ne_of_gt hd0) g)
      (contractivePosChainSet a d g) E'
      (dynamics_biTrajectory_affFiberStep_fst a d (ne_of_gt hd0) g)
      hd0.le hd1 hu (fun p' hp' ↦ hE'.2.2.1 p' hp' p hpE')
      (minDrift a g p.1.1 / (1 - d)) (maxDrift a g p.1.1 / (1 - d))
      (div_le_div_of_nonneg_right (minDrift_le_maxDrift hUcomp a hg p.1.1) h1d.le)
      (fun z hlo hhi hfst ↦ by rw [mem_contractivePosChainSet_iff, hfst]; exact ⟨hlo, hhi⟩)
      (fun hgt N ↦ (pos_forward_bounds hUcomp a d hd0 hd1 hg p.1 p.2 u N).2.1 hgt)
      (fun hlt N ↦ (pos_forward_bounds hUcomp a d hd0 hd1 hg p.1 p.2 u N).2.2 hlt)
      hp_not_E q (fun z hz ↦ hE.2.2.1 q hqE z hz) rfl
  exact not_isChainControllable_outside_posChainSet hUcomp a d hd0 hd1 hg hqE hp_not_E hqp

/-- **Proposition 11** (`\label{chaincontrolsetd>0}`, union form): for $0 < d < 1$ and $h \equiv 1$
over a compact connected control space $U$, $E = \bigcup_{x \in \mathbb{R}_+} D_x$ is a chain
control set of `affFiberStep a d hd g`. -/
theorem isChainControlSet_iUnion_contractivePosControlSet
    {U : Type*} [TopologicalSpace U] [Nonempty U]
    (hUcomp : IsCompact (Set.univ : Set U)) (hUconn : IsConnected (Set.univ : Set U))
    (a d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) {g : U → ℝ} (hg : Continuous g) :
    Dynamics.IsChainControlSet (affFiberStep a d (ne_of_gt hd0) g)
      (⋃ x : PosReal, contractivePosControlSet a d g x) := by
  rw [← contractivePosChainSet_eq_iUnion]
  exact isChainControlSet_contractivePosChainSet hUcomp hUconn a d hd0 hd1 hg

/-! ### 4. Unique chain control set for $-1 < d < 0$ (Proposition 12) -/

private lemma neg_boundary_lipschitz {U : Type*} [TopologicalSpace U] [Nonempty U]
    (hUcomp : IsCompact (Set.univ : Set U)) (a d : ℝ) {g : U → ℝ} (hg : Continuous g) :
    let U_b : ℝ → ℝ := fun t ↦ (maxDrift a g t + d * minDrift a g t) / (1 - d ^ 2)
    let L_b : ℝ → ℝ := fun t ↦ (d * maxDrift a g t + minDrift a g t) / (1 - d ^ 2)
    ∃ L : ℝ, 0 ≤ L ∧
      (∀ x₁ x₂ : PosReal, |U_b x₁.1 - U_b x₂.1| ≤ L * |x₁.1 - x₂.1|) ∧
      (∀ x₁ x₂ : PosReal, |L_b x₁.1 - L_b x₂.1| ≤ L * |x₁.1 - x₂.1|) := by
  obtain ⟨L₁, hL₁, hLip₁⟩ := exists_lipschitz_linear_drift_comb hUcomp a hg
    (1 / (1 - d ^ 2)) (d / (1 - d ^ 2))
  obtain ⟨L₂, hL₂, hLip₂⟩ := exists_lipschitz_linear_drift_comb hUcomp a hg
    (d / (1 - d ^ 2)) (1 / (1 - d ^ 2))
  refine ⟨max L₁ L₂, le_trans hL₁ (le_max_left _ _), fun x₁ x₂ ↦ ?_, fun x₁ x₂ ↦ ?_⟩
  · have h := hLip₁ x₁ x₂
    rw [show (1 / (1 - d ^ 2)) * maxDrift a g x₁.1 + (d / (1 - d ^ 2)) * minDrift a g x₁.1 =
        (maxDrift a g x₁.1 + d * minDrift a g x₁.1) / (1 - d ^ 2) by ring,
      show (1 / (1 - d ^ 2)) * maxDrift a g x₂.1 + (d / (1 - d ^ 2)) * minDrift a g x₂.1 =
        (maxDrift a g x₂.1 + d * minDrift a g x₂.1) / (1 - d ^ 2) by ring] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  · have h := hLip₂ x₁ x₂
    rw [show (d / (1 - d ^ 2)) * maxDrift a g x₁.1 + (1 / (1 - d ^ 2)) * minDrift a g x₁.1 =
        (d * maxDrift a g x₁.1 + minDrift a g x₁.1) / (1 - d ^ 2) by ring,
      show (d / (1 - d ^ 2)) * maxDrift a g x₂.1 + (1 / (1 - d ^ 2)) * minDrift a g x₂.1 =
        (d * maxDrift a g x₂.1 + minDrift a g x₂.1) / (1 - d ^ 2) by ring] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))

private theorem neg_forward_bounds {U : Type*} [TopologicalSpace U] [Nonempty U]
    (hUcomp : IsCompact (Set.univ : Set U)) (a d : ℝ) (hd_neg1 : -1 < d) (hd0 : d < 0)
    {g : U → ℝ} (hg : Continuous g) (s : PosReal) (y' : ℝ) (u : ℤ → U) (T : ℕ) :
    let L_b := (d * maxDrift a g s.1 + minDrift a g s.1) / (1 - d ^ 2)
    let U_b := (maxDrift a g s.1 + d * minDrift a g s.1) / (1 - d ^ 2)
    (L_b ≤ y' → y' ≤ U_b →
      L_b ≤ (Dynamics.biTrajectory (affFiberStep a d (ne_of_lt hd0) g) ⟨s, y'⟩ u T).2 ∧
      (Dynamics.biTrajectory (affFiberStep a d (ne_of_lt hd0) g) ⟨s, y'⟩ u T).2 ≤ U_b) ∧
    (U_b < y' →
      (Dynamics.biTrajectory (affFiberStep a d (ne_of_lt hd0) g) ⟨s, y'⟩ u T).2 ≤
        U_b + |d| ^ T * (y' - U_b) ∧
      L_b - |d| ^ T * (y' - U_b) ≤
        (Dynamics.biTrajectory (affFiberStep a d (ne_of_lt hd0) g) ⟨s, y'⟩ u T).2) ∧
    (y' < L_b →
      L_b - |d| ^ T * (L_b - y') ≤
        (Dynamics.biTrajectory (affFiberStep a d (ne_of_lt hd0) g) ⟨s, y'⟩ u T).2 ∧
      (Dynamics.biTrajectory (affFiberStep a d (ne_of_lt hd0) g) ⟨s, y'⟩ u T).2 ≤
        U_b + |d| ^ T * (L_b - y')) := by
  have hd2 : 0 < 1 - d ^ 2 := by nlinarith
  let L_b := (d * maxDrift a g s.1 + minDrift a g s.1) / (1 - d ^ 2)
  let U_b := (maxDrift a g s.1 + d * minDrift a g s.1) / (1 - d ^ 2)
  have hLU : L_b ≤ U_b := by
    dsimp [L_b, U_b]; rw [div_le_div_iff_of_pos_right hd2]
    nlinarith [minDrift_le_maxDrift hUcomp a hg s.1]
  have hinv : ∀ y₀ : ℝ, L_b ≤ y₀ → y₀ ≤ U_b →
      L_b ≤ affFiberSum a d g s.1 u T + d ^ T * y₀ ∧
        affFiberSum a d g s.1 u T + d ^ T * y₀ ≤ U_b := by
    intro y₀ hlo hhi
    have hmem := contractiveNegControlSet_invariant hUcomp a d hd_neg1 hd0 hg s
      (p := ⟨s, y₀⟩) (by rw [mem_contractiveNegControlSet_iff]; exact ⟨rfl, hlo, hhi⟩) u T
    rw [dynamics_biTrajectory_affFiberStep_natCast, mem_contractiveNegControlSet_iff] at hmem
    exact hmem.2
  rw [dynamics_biTrajectory_affFiberStep_natCast]
  exact affine_collar_bounds_of_invariant (affFiberSum a d g s.1 u T) d T L_b U_b hLU hinv y'

private theorem exists_neg_pair_controls {U : Type*} [TopologicalSpace U] [Nonempty U]
    (hUcomp : IsCompact (Set.univ : Set U)) (hUconn : IsConnected (Set.univ : Set U))
    (a d : ℝ) {g : U → ℝ} (hg : Continuous g) (x : ℝ) {y : ℝ}
    (hy : y ∈ Set.Icc ((d * maxDrift a g x + minDrift a g x) / (1 - d ^ 2))
      ((maxDrift a g x + d * minDrift a g x) / (1 - d ^ 2))) :
    ∃ u₁ u₂ : U, y = (d * drift a g u₁ x + drift a g u₂ x) / (1 - d ^ 2) := by
  let φ : U × U → ℝ := fun v ↦ (d * drift a g v.1 x + drift a g v.2 x) / (1 - d ^ 2)
  have hconn : IsConnected (Set.range φ) := by
    rw [← Set.image_univ, ← Set.univ_prod_univ]
    exact (hUconn.prod hUconn).image φ
      (((continuous_const.mul ((continuous_drift a hg x).comp continuous_fst)).add
        ((continuous_drift a hg x).comp continuous_snd)).div_const _).continuousOn
  obtain ⟨u_m, hum⟩ := exists_minDrift hUcomp a hg x
  obtain ⟨u_M, huM⟩ := exists_maxDrift hUcomp a hg x
  obtain ⟨⟨u₁, u₂⟩, hu⟩ := hconn.isPreconnected.ordConnected.out
    ⟨(u_M, u_m), by simp [φ, huM, hum]⟩ ⟨(u_m, u_M), by simp [φ, huM, hum, add_comm]⟩ hy
  exact ⟨u₁, u₂, hu.symm⟩

private lemma neg_oneStep_eq {U : Type*} (a d : ℝ) (hd : d ≠ 0) (hd2 : 1 - d ^ 2 ≠ 0)
    (g : U → ℝ) (x : PosReal) (u₁ u₂ : U) :
    affFiberStep a d hd g u₁ ⟨x, (d * drift a g u₁ x.1 + drift a g u₂ x.1) / (1 - d ^ 2)⟩ =
      ⟨x, (d * drift a g u₂ x.1 + drift a g u₁ x.1) / (1 - d ^ 2)⟩ := by
  refine affTwoPos_ext (by simp [affFiberStep_apply]) ?_
  simp only [affFiberStep_apply, drift_def]
  field_simp [hd2]; ring

private theorem neg_affFiberSum_alternating_even {U : Type*} (a d : ℝ) (hd2 : 1 - d ^ 2 ≠ 0)
    (g : U → ℝ) (x : ℝ) (u₁ u₂ : U) (m : ℕ) :
    affFiberSum a d g x (fun j ↦ if Even j then u₁ else u₂) (2 * m) =
      (1 - d ^ (2 * m)) * ((d * drift a g u₁ x + drift a g u₂ x) / (1 - d ^ 2)) := by
  let w : ℤ → U := fun j ↦ if Even j then u₁ else u₂
  change affFiberSum a d g x w (2 * m) =
    (1 - d ^ (2 * m)) * ((d * drift a g u₁ x + drift a g u₂ x) / (1 - d ^ 2))
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
    have hw_even : w (2 * m : ℕ) = u₁ :=
      ite_eq_left_iff.mpr fun h ↦ absurd (⟨m, by omega⟩ : Even ((2 * m : ℕ) : ℤ)) h
    have hw_odd : w ((2 * m + 1 : ℕ) : ℤ) = u₂ :=
      ite_eq_right_iff.mpr fun ⟨r, hr⟩ ↦ by omega
    rw [h2, affFiberSum_succ, affFiberSum_succ, hw_even, hw_odd, ih, ← h2,
      show d ^ (2 * (m + 1)) = d ^ 2 * d ^ (2 * m) by ring]
    field_simp [hd2]; ring

private theorem neg_fiber_chainControllable {U : Type*} [TopologicalSpace U] [Nonempty U]
    (hUcomp : IsCompact (Set.univ : Set U)) (hUconn : IsConnected (Set.univ : Set U))
    (a d : ℝ) (hd_neg1 : -1 < d) (hd0 : d < 0) {g : U → ℝ} (hg : Continuous g)
    (x : PosReal) (y z : ℝ)
    (hz : z ∈ Set.Icc ((d * maxDrift a g x.1 + minDrift a g x.1) / (1 - d ^ 2))
      ((maxDrift a g x.1 + d * minDrift a g x.1) / (1 - d ^ 2))) :
    Dynamics.IsChainControllable (affFiberStep a d (ne_of_lt hd0) g) ⟨x, y⟩ ⟨x, z⟩ := by
  have hd2 : 1 - d ^ 2 ≠ 0 := by nlinarith
  obtain ⟨u₁, u₂, hz_eq⟩ := exists_neg_pair_controls hUcomp hUconn a d hg x.1 hz
  refine fiber_chainControllable_of_contract (affFiberStep a d (ne_of_lt hd0) g)
    (abs_nonneg d) (abs_lt.mpr ⟨hd_neg1, by linarith⟩) x y z fun m ↦
    ⟨fun j ↦ if Even j then u₁ else u₂, 2 * m, by omega, ?_⟩
  rw [dynamics_biTrajectory_affFiberStep_natCast, dist_fiber,
    neg_affFiberSum_alternating_even a d hd2 g x.1 u₁ u₂ m, ← hz_eq]
  have hdiff : (1 - d ^ (2 * m)) * z + d ^ (2 * m) * y - z = d ^ (2 * m) * (y - z) := by ring
  rw [hdiff, abs_mul, abs_pow]

private lemma not_isChainControllable_outside_negChainSet
    {U : Type*} [TopologicalSpace U] [Nonempty U]
    (hUcomp : IsCompact (Set.univ : Set U)) (a d : ℝ) (hd_neg1 : -1 < d) (hd0 : d < 0)
    {g : U → ℝ} (hg : Continuous g) {p₀ q : AffTwoPos}
    (hp₀ : (d * maxDrift a g p₀.1.1 + minDrift a g p₀.1.1) / (1 - d ^ 2) ≤ p₀.2 ∧
      p₀.2 ≤ (maxDrift a g p₀.1.1 + d * minDrift a g p₀.1.1) / (1 - d ^ 2))
    (hq : ¬ ((d * maxDrift a g q.1.1 + minDrift a g q.1.1) / (1 - d ^ 2) ≤ q.2 ∧
      q.2 ≤ (maxDrift a g q.1.1 + d * minDrift a g q.1.1) / (1 - d ^ 2))) :
    ¬ Dynamics.IsChainControllable (affFiberStep a d (ne_of_lt hd0) g) p₀ q := by
  obtain ⟨L, hL, hU_lip, hL_lip⟩ := neg_boundary_lipschitz hUcomp a d hg
  have habs1 : |d| < 1 := abs_lt.mpr ⟨hd_neg1, by linarith⟩
  exact not_isChainControllable_outside_collar (affFiberStep a d (ne_of_lt hd0) g)
    (dynamics_biTrajectory_affFiberStep_fst a d (ne_of_lt hd0) g)
    (fun t ↦ (d * maxDrift a g t + minDrift a g t) / (1 - d ^ 2))
    (fun t ↦ (maxDrift a g t + d * minDrift a g t) / (1 - d ^ 2))
    hL hU_lip hL_lip (abs_nonneg d) habs1
    (fun s y' u T ↦ (neg_forward_bounds hUcomp a d hd_neg1 hd0 hg s y' u T).1)
    (fun s y' u T ↦ (neg_forward_bounds hUcomp a d hd_neg1 hd0 hg s y' u T).2.1)
    (fun s y' u T ↦ (neg_forward_bounds hUcomp a d hd_neg1 hd0 hg s y' u T).2.2)
    hp₀ hq

private lemma neg_lower_le_upper {U : Type*} [TopologicalSpace U] [Nonempty U]
    (hUcomp : IsCompact (Set.univ : Set U)) (a d : ℝ) (hd2 : 0 < 1 - d ^ 2)
    {g : U → ℝ} (hg : Continuous g) (t : ℝ) :
    (d * maxDrift a g t + minDrift a g t) / (1 - d ^ 2) ≤
      (maxDrift a g t + d * minDrift a g t) / (1 - d ^ 2) := by
  have hd1 : d < 1 := by nlinarith
  rw [div_le_div_iff_of_pos_right hd2]
  nlinarith [minDrift_le_maxDrift hUcomp a hg t]

/-- **Proposition 12**: for $-1 < d < 0$ and $h \equiv 1$ over a compact connected control
space $U$, `contractiveNegChainSet a d g` is a chain control set of `affFiberStep a d hd g`. -/
theorem isChainControlSet_contractiveNegChainSet {U : Type*} [TopologicalSpace U] [Nonempty U]
    (hUcomp : IsCompact (Set.univ : Set U)) (hUconn : IsConnected (Set.univ : Set U))
    (a d : ℝ) (hd_neg1 : -1 < d) (hd0 : d < 0) {g : U → ℝ} (hg : Continuous g) :
    Dynamics.IsChainControlSet (affFiberStep a d (ne_of_lt hd0) g)
      (contractiveNegChainSet a d g) := by
  let hd : d ≠ 0 := ne_of_lt hd0
  let f := affFiberStep a d hd g
  have hd2 : 0 < 1 - d ^ 2 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨⟨⟨1, zero_lt_one⟩, (d * maxDrift a g 1 + minDrift a g 1) / (1 - d ^ 2)⟩, ?_⟩
    rw [mem_contractiveNegChainSet_iff]
    exact ⟨le_rfl, neg_lower_le_upper hUcomp a d hd2 hg 1⟩
  · intro p hp
    rw [mem_contractiveNegChainSet_iff] at hp
    obtain ⟨u₁, u₂, hy⟩ := exists_neg_pair_controls hUcomp hUconn a d hg p.1.1 hp
    let y₀ := (d * drift a g u₁ p.1.1 + drift a g u₂ p.1.1) / (1 - d ^ 2)
    let y₁ := (d * drift a g u₂ p.1.1 + drift a g u₁ p.1.1) / (1 - d ^ 2)
    have hp_eq : p = ⟨p.1, y₀⟩ := affTwoPos_ext rfl hy
    refine ⟨fun j ↦ if Even j then u₁ else u₂, fun k ↦ ?_⟩
    rw [hp_eq, biTrajectory_eq_of_twoPeriodic f
      (neg_oneStep_eq a d hd hd2.ne' g p.1 u₁ u₂) (neg_oneStep_eq a d hd hd2.ne' g p.1 u₂ u₁) k]
    split_ifs
    · rw [← hp_eq, mem_contractiveNegChainSet_iff]; exact hp
    · rw [mem_contractiveNegChainSet_iff]
      have hu1_min := minDrift_le_drift hUcomp a hg p.1.1 u₁
      have hu1_max := drift_le_maxDrift hUcomp a hg p.1.1 u₁
      have hu2_min := minDrift_le_drift hUcomp a hg p.1.1 u₂
      have hu2_max := drift_le_maxDrift hUcomp a hg p.1.1 u₂
      dsimp [y₁]
      exact ⟨by rw [div_le_div_iff_of_pos_right hd2]; nlinarith,
        by rw [div_le_div_iff_of_pos_right hd2]; nlinarith⟩
  · intro p hp q hq
    rw [mem_contractiveNegChainSet_iff] at hp hq
    obtain ⟨u_m, u_M, _, _, hum_drift, huM_drift⟩ := exists_global_extrema_drift hUcomp a hg
    obtain ⟨L, hL, hLip_ub, _⟩ := neg_boundary_lipschitz hUcomp a d hg
    let φ : ℝ → ℝ := fun t ↦ (maxDrift a g t + d * minDrift a g t) / (1 - d ^ 2)
    let w : ℤ → U := fun j ↦ if Even j then u_m else u_M
    have hper : ∀ (s : PosReal) (m : ℕ), 1 ≤ m →
        Dynamics.biTrajectory f ⟨s, φ s.1⟩ w ((m * 2 : ℕ) : ℤ) = ⟨s, φ s.1⟩ := by
      intro s m _
      have hφ_eq : φ s.1 = (d * drift a g u_m s.1 + drift a g u_M s.1) / (1 - d ^ 2) := by
        dsimp [φ]; rw [hum_drift s.1 s.2, huM_drift s.1 s.2]; ring
      rw [hφ_eq, biTrajectory_eq_of_twoPeriodic f
        (neg_oneStep_eq a d hd hd2.ne' g s u_m u_M) (neg_oneStep_eq a d hd hd2.ne' g s u_M u_m)]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (⟨m, by omega⟩ : Even (((m * 2 : ℕ) : ℤ))) h
    have h1 := neg_fiber_chainControllable hUcomp hUconn a d hd_neg1 hd0 hg p.1 p.2 (φ p.1.1)
      ⟨neg_lower_le_upper hUcomp a d hd2 hg p.1.1, le_rfl⟩
    have h2 := isChainControllable_section f φ hL hLip_ub (by omega) w hper p.1 q.1
    have h3 := neg_fiber_chainControllable hUcomp hUconn a d hd_neg1 hd0 hg q.1 (φ q.1.1) q.2 hq
    exact (h1.trans h2).trans h3
  · intro E' hsub _ hchain'
    apply Set.Subset.antisymm _ hsub
    intro q hqE'
    by_contra hqE
    rw [mem_contractiveNegChainSet_iff] at hqE
    let p₀ : AffTwoPos :=
      ⟨⟨1, zero_lt_one⟩, (d * maxDrift a g 1 + minDrift a g 1) / (1 - d ^ 2)⟩
    have hp₀E :
        (d * maxDrift a g p₀.1.1 + minDrift a g p₀.1.1) / (1 - d ^ 2) ≤ p₀.2 ∧
        p₀.2 ≤ (maxDrift a g p₀.1.1 + d * minDrift a g p₀.1.1) / (1 - d ^ 2) :=
      ⟨le_rfl, neg_lower_le_upper hUcomp a d hd2 hg 1⟩
    exact not_isChainControllable_outside_negChainSet hUcomp a d hd_neg1 hd0 hg
      hp₀E hqE (hchain' p₀ (hsub hp₀E) q hqE')

/-- Uniqueness in **Proposition 12**: for $-1 < d < 0$, any chain control set `E'` of
`affFiberStep a d hd g` coincides with `contractiveNegChainSet a d g`. -/
theorem eq_contractiveNegChainSet_of_isChainControlSet {U : Type*} [TopologicalSpace U] [Nonempty U]
    (hUcomp : IsCompact (Set.univ : Set U)) (hUconn : IsConnected (Set.univ : Set U))
    (a d : ℝ) (hd_neg1 : -1 < d) (hd0 : d < 0) {g : U → ℝ} (hg : Continuous g)
    {E' : Set AffTwoPos}
    (hE' : Dynamics.IsChainControlSet (affFiberStep a d (ne_of_lt hd0) g) E') :
    E' = contractiveNegChainSet a d g := by
  have hE := isChainControlSet_contractiveNegChainSet hUcomp hUconn a d hd_neg1 hd0 hg
  obtain ⟨p, hpE'⟩ := hE'.1
  have hd2 : 0 < 1 - d ^ 2 := by nlinarith
  let U_b : ℝ → ℝ := fun t ↦ (maxDrift a g t + d * minDrift a g t) / (1 - d ^ 2)
  let L_b : ℝ → ℝ := fun t ↦ (d * maxDrift a g t + minDrift a g t) / (1 - d ^ 2)
  let q : AffTwoPos := ⟨p.1, U_b p.1.1⟩
  have hqE : q ∈ contractiveNegChainSet a d g := by
    rw [mem_contractiveNegChainSet_iff]
    exact ⟨neg_lower_le_upper hUcomp a d hd2 hg p.1.1, le_rfl⟩
  by_contra hne
  have hdisj : Disjoint E' (contractiveNegChainSet a d g) := by
    by_contra hnd; exact hne (hE'.eq_of_not_disjoint hE hnd)
  obtain ⟨u, hu⟩ := hE'.2.1 p hpE'
  have hp_not_E : ¬ (L_b p.1.1 ≤ p.2 ∧ p.2 ≤ U_b p.1.1) := fun hpE ↦
    Set.disjoint_left.mp hdisj hpE' hpE
  have habs1 : |d| < 1 := abs_lt.mpr ⟨hd_neg1, by linarith⟩
  have hqp : Dynamics.IsChainControllable (affFiberStep a d (ne_of_lt hd0) g) q p := by
    refine approx_chainControllable_to_collar (affFiberStep a d (ne_of_lt hd0) g)
      (contractiveNegChainSet a d g) E'
      (dynamics_biTrajectory_affFiberStep_fst a d (ne_of_lt hd0) g)
      (abs_nonneg d) habs1 hu (fun p' hp' ↦ hE'.2.2.1 p' hp' p hpE')
      (L_b p.1.1) (U_b p.1.1) (neg_lower_le_upper hUcomp a d hd2 hg p.1.1)
      (fun z hlo hhi hfst ↦ by rw [mem_contractiveNegChainSet_iff, hfst]; exact ⟨hlo, hhi⟩)
      (fun hgt N ↦ (neg_forward_bounds hUcomp a d hd_neg1 hd0 hg p.1 p.2 u N).2.1 hgt)
      (fun hlt N ↦ (neg_forward_bounds hUcomp a d hd_neg1 hd0 hg p.1 p.2 u N).2.2 hlt)
      hp_not_E q (fun z hz ↦ hE.2.2.1 q hqE z hz) rfl
  exact not_isChainControllable_outside_negChainSet hUcomp a d hd_neg1 hd0 hg hqE hp_not_E hqp

/-- **Proposition 12** (union form): for $-1 < d < 0$ and $h \equiv 1$ over a compact connected
control space $U$, $E = \bigcup_{x \in \mathbb{R}_+} D_x$ is a chain control set of
`affFiberStep a d hd g`. -/
theorem isChainControlSet_iUnion_contractiveNegControlSet
    {U : Type*} [TopologicalSpace U] [Nonempty U]
    (hUcomp : IsCompact (Set.univ : Set U)) (hUconn : IsConnected (Set.univ : Set U))
    (a d : ℝ) (hd_neg1 : -1 < d) (hd0 : d < 0) {g : U → ℝ} (hg : Continuous g) :
    Dynamics.IsChainControlSet (affFiberStep a d (ne_of_lt hd0) g)
      (⋃ x : PosReal, contractiveNegControlSet a d g x) := by
  rw [← contractiveNegChainSet_eq_iUnion]
  exact isChainControlSet_contractiveNegChainSet hUcomp hUconn a d hd_neg1 hd0 hg

/-! ### 5. Concrete witnesses for Propositions 11 and 12 -/

private lemma unitInterval_control_data :
    Nonempty (Set.Icc (-1 : ℝ) 1) ∧
      IsCompact (Set.univ : Set (Set.Icc (-1 : ℝ) 1)) ∧
      IsConnected (Set.univ : Set (Set.Icc (-1 : ℝ) 1)) ∧
      Continuous (Subtype.val : Set.Icc (-1 : ℝ) 1 → ℝ) ∧
      (Subtype.val : Set.Icc (-1 : ℝ) 1 → ℝ) ⟨-1, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩ =
        sInf (Set.range (Subtype.val : Set.Icc (-1 : ℝ) 1 → ℝ)) ∧
      (Subtype.val : Set.Icc (-1 : ℝ) 1 → ℝ) ⟨1, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩ =
        sSup (Set.range (Subtype.val : Set.Icc (-1 : ℝ) 1 → ℝ)) := by
  have hrange : Set.range (Subtype.val : Set.Icc (-1 : ℝ) 1 → ℝ) = Set.Icc (-1 : ℝ) 1 :=
    Subtype.range_coe
  exact ⟨⟨⟨0, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩⟩,
    isCompact_iff_isCompact_univ.mp isCompact_Icc,
    @isConnected_univ _ _ (isConnected_iff_connectedSpace.mp (isConnected_Icc (by norm_num))),
    continuous_subtype_val,
    by rw [hrange, csInf_Icc (by norm_num)], by rw [hrange, csSup_Icc (by norm_num)]⟩

/-- **Figure 2 (`img1.jpeg`) instantiation**: for $a = -1/2 < 0$, $d = 1/2$, $U = [-1, 1]$, and
$g(u) = u$, the unique chain control set is the conical wedge
$E = \{(x, y) \in \mathrm{Aff}(2,\mathbb{R})_+ \mid 1 - 3 x \le y \le 1 + x\}$, bounded above by
$\eta(x) = 1 + x$ (positive slope) and below by $\mu(x) = 1 - 3 x$ (negative slope crossing
$y = 0$), meeting the vertical axis at $\frac{-a}{1 - d} = 1 > 0$. -/
theorem figure2_example_chainControlSet :
    let U := Set.Icc (-1 : ℝ) 1
    let g : U → ℝ := Subtype.val
    let E := contractivePosChainSet (-1 / 2) (1 / 2) g
    Dynamics.IsChainControlSet (affFiberStep (-1 / 2) (1 / 2) (by norm_num) g) E ∧
      (∀ E' : Set AffTwoPos,
        Dynamics.IsChainControlSet (affFiberStep (-1 / 2) (1 / 2) (by norm_num) g) E' → E' = E) ∧
      (∀ x : ℝ, 0 < x → lowerBoundary (-1 / 2) (1 / 2) g x = 1 - 3 * x) ∧
      (∀ x : ℝ, 0 < x → upperBoundary (-1 / 2) (1 / 2) g x = 1 + x) ∧
      E = {p : AffTwoPos | p.2 ∈ Set.Icc (1 - 3 * p.1.1) (1 + p.1.1)} := by
  dsimp only
  obtain ⟨hneU, hUcomp, hUconn, hg, hinf, hsup⟩ := unitInterval_control_data
  have hlo : ∀ x : ℝ, 0 < x →
      lowerBoundary (-1 / 2) (1 / 2) (Subtype.val : Set.Icc (-1 : ℝ) 1 → ℝ) x = 1 - 3 * x :=
    fun x hx ↦ by rw [lowerBoundary_eq_of_pos hUcomp (-1 / 2) (1 / 2) hg hx hinf]; ring
  have hhi : ∀ x : ℝ, 0 < x →
      upperBoundary (-1 / 2) (1 / 2) (Subtype.val : Set.Icc (-1 : ℝ) 1 → ℝ) x = 1 + x :=
    fun x hx ↦ by rw [upperBoundary_eq_of_pos hUcomp (-1 / 2) (1 / 2) hg hx hsup]; ring
  refine ⟨isChainControlSet_contractivePosChainSet hUcomp hUconn (-1 / 2) (1 / 2)
      (by norm_num) (by norm_num) hg,
    fun E' hE' ↦ eq_contractivePosChainSet_of_isChainControlSet hUcomp hUconn (-1 / 2) (1 / 2)
      (by norm_num) (by norm_num) hg hE',
    hlo, hhi, ?_⟩
  ext p
  simp only [contractivePosChainSet, Set.mem_ofPred_eq, Set.mem_Icc]
  have hlo_p := hlo p.1.1 p.1.2
  have hhi_p := hhi p.1.1 p.1.2
  rw [lowerBoundary_def] at hlo_p
  rw [upperBoundary_def] at hhi_p
  rw [hlo_p, hhi_p]

/-- Non-vacuity witness for **Proposition 12** ($-1 < d < 0$): for $a = 0$, $d = -1/2$,
$U = [-1, 1]$, and $g(u) = u$, the unique chain control set is
$E = \{(x, y) \in \mathrm{Aff}(2,\mathbb{R})_+ \mid -2 x \le y \le 2 x\} =
\bigcup_{x \in \mathbb{R}_+} D_x$. -/
theorem contractiveNegChainSet_example :
    let U := Set.Icc (-1 : ℝ) 1
    let g : U → ℝ := Subtype.val
    let E := contractiveNegChainSet 0 (-1 / 2) g
    Dynamics.IsChainControlSet (affFiberStep 0 (-1 / 2) (by norm_num) g) E ∧
      (∀ E' : Set AffTwoPos,
        Dynamics.IsChainControlSet (affFiberStep 0 (-1 / 2) (by norm_num) g) E' → E' = E) ∧
      E = (⋃ x : PosReal, contractiveNegControlSet 0 (-1 / 2) g x) ∧
      E = {p : AffTwoPos | p.2 ∈ Set.Icc (-2 * p.1.1) (2 * p.1.1)} := by
  dsimp only
  obtain ⟨hneU, hUcomp, hUconn, hg, hinf, hsup⟩ := unitInterval_control_data
  refine ⟨isChainControlSet_contractiveNegChainSet hUcomp hUconn 0 (-1 / 2)
      (by norm_num) (by norm_num) hg,
    fun E' hE' ↦ eq_contractiveNegChainSet_of_isChainControlSet hUcomp hUconn 0 (-1 / 2)
      (by norm_num) (by norm_num) hg hE',
    contractiveNegChainSet_eq_iUnion 0 (-1 / 2) _, ?_⟩
  ext p
  simp only [contractiveNegChainSet, Set.mem_ofPred_eq, Set.mem_Icc]
  have hmin : minDrift 0 (Subtype.val : Set.Icc (-1 : ℝ) 1 → ℝ) p.1.1 = -p.1.1 := by
    rw [minDrift_eq_of_pos hUcomp 0 hg p.1.2 hinf]; ring
  have hmax : maxDrift 0 (Subtype.val : Set.Icc (-1 : ℝ) 1 → ℝ) p.1.1 = p.1.1 := by
    rw [maxDrift_eq_of_pos hUcomp 0 hg p.1.2 hsup]; ring
  rw [hmin, hmax,
    show ((-1 / 2 : ℝ) * p.1.1 + -p.1.1) / (1 - (-1 / 2 : ℝ) ^ 2) = -2 * p.1.1 by ring,
    show (p.1.1 + (-1 / 2 : ℝ) * -p.1.1) / (1 - (-1 / 2 : ℝ) ^ 2) = 2 * p.1.1 by ring]

end Papers.arxiv_2304_08705
