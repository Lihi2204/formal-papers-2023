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

public import Papers.arxiv_2304_08705.AffineGroupSystem
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Algebra.Ring.Parity

/-!
# Contractive Chain Control Boundary Curves and Collar Barrier Infrastructure

This module provides shared boundary-curve formulas, global extremal drift estimates, Lipschitz
bounds, periodic orbit characterizations, section chain-controllability walks, and contractive
collar barrier estimates for Section 4 of Cavalheiro, Santana, and Cossich (`arXiv:2304.08705v1`)
on $\mathrm{Aff}(2,\mathbb{R})_+$. All results are proved under standard Lean axioms.

## Main declarations

- `upperBoundary`, `lowerBoundary`, `upperBoundary_eq_of_pos`, `lowerBoundary_eq_of_pos`:
  boundary curves $\eta(x) = M(x)/(1 - d)$ and $\mu(x) = m(x)/(1 - d)$ and their explicit linear
  forms on $\mathbb{R}_+$.
- `exists_global_extrema_drift`, `exists_lipschitz_linear_drift_comb`: global minimizing/maximizing
  controls $u_m, u_M \in U$ and Lipschitz bounds for linear combinations of $M(x)$ and $m(x)$.
- `biTrajectory_eq_of_fixed`, `biTrajectory_eq_of_twoPeriodic`: bi-infinite trajectory formulas
  for fixed points and $2$-periodic orbits.
- `isChainControllable_section`: chain controllability along a Lipschitz section over
  $\mathbb{R}_+$ formed by periodic orbits.
- `isChainControllable_of_approx_set`: extending chain controllability via arbitrarily close
  approximations inside a chain-controllable set.
- `not_isChainControllable_outside_collar`: contractive collar barrier preventing chain
  reachability from inside a Lipschitz strip $[L_b(x), U_b(x)]$ to any point outside it.
-/

public section

namespace Papers.arxiv_2304_08705

/-! ### 1. Boundary curves $\eta(x)$ and $\mu(x)$ -/

/-- Upper boundary curve $\eta(x) = \frac{M(x)}{1 - d}$ of the contractive chain control set. -/
noncomputable def upperBoundary {U : Type*} (a d : ℝ) (g : U → ℝ) (x : ℝ) : ℝ :=
  maxDrift a g x / (1 - d)

/-- Definitional unfolding of `upperBoundary`. -/
lemma upperBoundary_def {U : Type*} (a d : ℝ) (g : U → ℝ) (x : ℝ) :
    upperBoundary a d g x = maxDrift a g x / (1 - d) := by rfl

/-- Lower boundary curve $\mu(x) = \frac{m(x)}{1 - d}$ of the contractive chain control set. -/
noncomputable def lowerBoundary {U : Type*} (a d : ℝ) (g : U → ℝ) (x : ℝ) : ℝ :=
  minDrift a g x / (1 - d)

/-- Definitional unfolding of `lowerBoundary`. -/
lemma lowerBoundary_def {U : Type*} (a d : ℝ) (g : U → ℝ) (x : ℝ) :
    lowerBoundary a d g x = minDrift a g x / (1 - d) := by rfl

/-- Explicit linear formula for the upper boundary curve on $\mathbb{R}_+$: for $x > 0$ and
$g(u_M) = \sup_{u \in U} g(u)$, $\eta(x) = \frac{a + g(u_M)}{1 - d} x - \frac{a}{1 - d}$. -/
theorem upperBoundary_eq_of_pos {U : Type*} [TopologicalSpace U]
    (hUcomp : IsCompact (Set.univ : Set U)) (a d : ℝ) {g : U → ℝ} (hg : Continuous g)
    {x : ℝ} (hx : 0 < x) {u_M : U} (huM : g u_M = sSup (Set.range g)) :
    upperBoundary a d g x = (a + g u_M) / (1 - d) * x - a / (1 - d) := by
  have : Nonempty U := ⟨u_M⟩
  rw [upperBoundary_def, maxDrift_eq_of_pos hUcomp a hg hx huM]
  ring

/-- Explicit linear formula for the lower boundary curve on $\mathbb{R}_+$: for $x > 0$ and
$g(u_m) = \inf_{u \in U} g(u)$, $\mu(x) = \frac{a + g(u_m)}{1 - d} x - \frac{a}{1 - d}$. -/
theorem lowerBoundary_eq_of_pos {U : Type*} [TopologicalSpace U]
    (hUcomp : IsCompact (Set.univ : Set U)) (a d : ℝ) {g : U → ℝ} (hg : Continuous g)
    {x : ℝ} (hx : 0 < x) {u_m : U} (hum : g u_m = sInf (Set.range g)) :
    lowerBoundary a d g x = (a + g u_m) / (1 - d) * x - a / (1 - d) := by
  have : Nonempty U := ⟨u_m⟩
  rw [lowerBoundary_def, minDrift_eq_of_pos hUcomp a hg hx hum]
  ring

/-! ### 2. Global extremal controls and Lipschitz drift bounds on $\mathbb{R}_+$ -/

/-- Existence of global minimizing and maximizing controls $u_m, u_M \in U$ realizing $m(x)$ and
$M(x)$ simultaneously for all $x > 0$. -/
theorem exists_global_extrema_drift {U : Type*} [TopologicalSpace U] [Nonempty U]
    (hUcomp : IsCompact (Set.univ : Set U)) (a : ℝ) {g : U → ℝ} (hg : Continuous g) :
    ∃ u_m u_M : U,
      (∀ x : ℝ, 0 < x → minDrift a g x = (a + g u_m) * x - a) ∧
      (∀ x : ℝ, 0 < x → maxDrift a g x = (a + g u_M) * x - a) ∧
      (∀ x : ℝ, 0 < x → drift a g u_m x = minDrift a g x) ∧
      (∀ x : ℝ, 0 < x → drift a g u_M x = maxDrift a g x) := by
  have hcomp_g : IsCompact (Set.range g) := by
    rw [← Set.image_univ]
    exact hUcomp.image hg
  obtain ⟨u_m, hum⟩ := hcomp_g.sInf_mem (Set.range_nonempty g)
  obtain ⟨u_M, huM⟩ := hcomp_g.sSup_mem (Set.range_nonempty g)
  refine ⟨u_m, u_M, fun x hx ↦ minDrift_eq_of_pos hUcomp a hg hx hum,
    fun x hx ↦ maxDrift_eq_of_pos hUcomp a hg hx huM, ?_, ?_⟩
  · intro x hx
    rw [minDrift_eq_of_pos hUcomp a hg hx hum, drift_def]
  · intro x hx
    rw [maxDrift_eq_of_pos hUcomp a hg hx huM, drift_def]

/-- Global Lipschitz bound on $\mathbb{R}_+$ for any linear combination $\alpha M(x) + \beta m(x)$
of the extremal drift functions. -/
theorem exists_lipschitz_linear_drift_comb {U : Type*} [TopologicalSpace U] [Nonempty U]
    (hUcomp : IsCompact (Set.univ : Set U)) (a : ℝ) {g : U → ℝ} (hg : Continuous g)
    (α β : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x₁ x₂ : PosReal,
      |(α * maxDrift a g x₁.1 + β * minDrift a g x₁.1) -
        (α * maxDrift a g x₂.1 + β * minDrift a g x₂.1)| ≤ L * |x₁.1 - x₂.1| := by
  obtain ⟨u_m, u_M, hmin, hmax, _, _⟩ := exists_global_extrema_drift hUcomp a hg
  refine ⟨|α * (a + g u_M) + β * (a + g u_m)|, abs_nonneg _, fun x₁ x₂ ↦ ?_⟩
  rw [hmax x₁.1 x₁.2, hmin x₁.1 x₁.2, hmax x₂.1 x₂.2, hmin x₂.1 x₂.2]
  have hdiff :
      (α * ((a + g u_M) * x₁.1 - a) + β * ((a + g u_m) * x₁.1 - a)) -
        (α * ((a + g u_M) * x₂.1 - a) + β * ((a + g u_m) * x₂.1 - a)) =
      (α * (a + g u_M) + β * (a + g u_m)) * (x₁.1 - x₂.1) := by ring
  rw [hdiff, abs_mul]

/-! ### 3. Bi-infinite periodic orbits, chain walks, and collar barriers -/

/-- A fixed point under a constant control sequence stays constant along its entire bi-infinite
trajectory. -/
theorem biTrajectory_eq_of_fixed {X U : Type*} (f : U → X ≃ X) {p : X} {α : U}
    (hfix : f α p = p) (k : ℤ) :
    Dynamics.biTrajectory f p (fun _ ↦ α) k = p := by
  have hsymm : (f α).symm p = p := by
    rw [Equiv.symm_apply_eq]
    exact hfix.symm
  induction k using Int.induction_on with
  | zero => exact Dynamics.biTrajectory_zero f p (fun _ ↦ α)
  | succ k ih =>
    rw [Dynamics.biTrajectory_add_one, ih, hfix]
  | pred k ih =>
    rw [Dynamics.biTrajectory_sub_one, ih, hsymm]

/-- An alternating $2$-cycle $f_{u_1}(p_0) = p_1$, $f_{u_2}(p_1) = p_0$ produces a $2$-periodic
bi-infinite trajectory under the alternating control sequence. -/
theorem biTrajectory_eq_of_twoPeriodic {X U : Type*} (f : U → X ≃ X) {p₀ p₁ : X}
    {u₁ u₂ : U} (h01 : f u₁ p₀ = p₁) (h10 : f u₂ p₁ = p₀) (k : ℤ) :
    Dynamics.biTrajectory f p₀ (fun j ↦ if Even j then u₁ else u₂) k =
      if Even k then p₀ else p₁ := by
  have hsymm01 : (f u₁).symm p₁ = p₀ := by
    rw [Equiv.symm_apply_eq]
    exact h01.symm
  have hsymm10 : (f u₂).symm p₀ = p₁ := by
    rw [Equiv.symm_apply_eq]
    exact h10.symm
  let w : ℤ → U := fun j ↦ if Even j then u₁ else u₂
  change Dynamics.biTrajectory f p₀ w k = if Even k then p₀ else p₁
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [Dynamics.biTrajectory_add_one, ih]
    by_cases hk : Even k
    · have hk1 : ¬ Even ((k : ℤ) + 1) := by
        obtain ⟨m, hm⟩ := hk
        intro ⟨r, hr⟩
        omega
      simp [w, hk, hk1, h01]
    · have hk1 : Even ((k : ℤ) + 1) := by
        rcases Nat.even_or_odd k with he | ⟨m, hm⟩
        · exact absurd he hk
        · exact ⟨m + 1, by omega⟩
      simp [w, hk, hk1, h10]
  | pred k ih =>
    rw [Dynamics.biTrajectory_sub_one, ih]
    by_cases hk : Even (-(k : ℤ))
    · have hk1 : ¬ Even (-(k : ℤ) - 1) := by
        obtain ⟨m, hm⟩ := hk
        intro ⟨r, hr⟩
        omega
      simp [w, hk, hk1, hsymm10]
    · have hk1 : Even (-(k : ℤ) - 1) := by
        rcases Int.even_or_odd (-(k : ℤ)) with he | ⟨m, hm⟩
        · exact absurd he hk
        · exact ⟨m, by omega⟩
      simp [w, hk, hk1, hsymm01]

/-- Chain controllability along a Lipschitz graph $s \mapsto \langle s, \varphi(s) \rangle$ over
$\mathbb{R}_+$ whose points are $k_0$-periodic under a fixed control sequence $w$. -/
theorem isChainControllable_section {U : Type*} (f : U → AffTwoPos ≃ AffTwoPos)
    (φ : ℝ → ℝ) {L : ℝ} (_hL : 0 ≤ L)
    (hφ_lip : ∀ x₁ x₂ : PosReal, |φ x₁.1 - φ x₂.1| ≤ L * |x₁.1 - x₂.1|)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (w : ℤ → U)
    (hper : ∀ (s : PosReal) (m : ℕ), 1 ≤ m →
      Dynamics.biTrajectory f ⟨s, φ s.1⟩ w ((m * k₀ : ℕ) : ℤ) = ⟨s, φ s.1⟩)
    (x z : PosReal) :
    Dynamics.IsChainControllable f ⟨x, φ x.1⟩ ⟨z, φ z.1⟩ := by
  intro ε hε k hk
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((L + 1) * |z.1 - x.1| / ε)
  let N : ℕ := N₀ + 1
  have hN_pos : (0 : ℝ) < N := by positivity
  let T : ℕ := (k + 1) * k₀
  have hTk : k ≤ T := by
    calc
      k ≤ k + 1 := Nat.le_succ k
      _ = (k + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (k + 1) * k₀ := Nat.mul_le_mul_left (k + 1) hk₀
  have hs_pos : ∀ i : Fin (N + 1), 0 < (1 - (i.1 : ℝ) / N) * x.1 + ((i.1 : ℝ) / N) * z.1 := by
    intro i
    have hi_nonneg : 0 ≤ (i.1 : ℝ) / N := div_nonneg (Nat.cast_nonneg i.1) hN_pos.le
    have hi_le : (i.1 : ℝ) / N ≤ 1 := by
      rw [div_le_one hN_pos]
      exact Nat.cast_le.mpr (Nat.le_of_lt_succ i.2)
    have h1 : 0 ≤ (1 - (i.1 : ℝ) / N) * x.1 := mul_nonneg (sub_nonneg.mpr hi_le) x.2.le
    have h2 : 0 ≤ ((i.1 : ℝ) / N) * z.1 := mul_nonneg hi_nonneg z.2.le
    by_cases h0 : (i.1 : ℝ) / N = 0
    · simp [h0, x.2]
    · have hipos : 0 < (i.1 : ℝ) / N := lt_of_le_of_ne hi_nonneg (Ne.symm h0)
      linarith [mul_pos hipos z.2]
  let s : Fin (N + 1) → PosReal := fun i ↦
    ⟨(1 - (i.1 : ℝ) / N) * x.1 + ((i.1 : ℝ) / N) * z.1, hs_pos i⟩
  let xs : Fin (N + 1) → AffTwoPos := fun i ↦ ⟨s i, φ (s i).1⟩
  refine ⟨N, by omega, xs, fun _ ↦ w, fun _ ↦ T, ?_, ?_, fun _ ↦ hTk, fun i ↦ ?_⟩
  · refine affTwoPos_ext ?_ ?_
    · simp [xs, s]
    · have hs0 : (s 0).1 = x.1 := by simp [s]
      simp [xs, hs0]
  · refine affTwoPos_ext ?_ ?_
    · simp [xs, s]
    · have hsN : (s (Fin.last N)).1 = z.1 := by simp [s]
      simp [xs, hsN]
  · rw [hper (s i.castSucc) (k + 1) (by omega)]
    have hstep_fst : (s i.castSucc).1 - (s i.succ).1 = -(z.1 - x.1) / N := by
      simp only [s, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      field_simp [hN_pos.ne']
      ring
    have habs_fst : |(s i.castSucc).1 - (s i.succ).1| = |z.1 - x.1| / N := by
      rw [hstep_fst, abs_div, abs_neg, abs_of_pos hN_pos]
    have hlip_i := hφ_lip (s i.castSucc) (s i.succ)
    have hdist_le := dist_le_abs_add_abs (xs i.castSucc) (xs i.succ)
    have hdist : dist (xs i.castSucc) (xs i.succ) ≤ (L + 1) * (|z.1 - x.1| / N) := by
      dsimp [xs] at hdist_le ⊢
      rw [habs_fst] at hlip_i hdist_le
      linarith
    have hN_gt : (L + 1) * |z.1 - x.1| / ε < N := by
      have : (N₀ : ℝ) < N := by simp [N]
      linarith
    have hlt_eps : (L + 1) * (|z.1 - x.1| / N) < ε := by
      rw [← mul_div_assoc]
      rw [div_lt_iff₀ hN_pos]
      rw [div_lt_iff₀ hε] at hN_gt
      linarith
    exact lt_of_le_of_lt hdist hlt_eps

/-- Chain controllability to `p` from `q` via arbitrarily close approximations `p'` to a
chain-controllable set `E` that can themselves chain-reach `p`. -/
theorem isChainControllable_of_approx_set {X U : Type*} [PseudoMetricSpace X]
    (f : U → X ≃ X) (E : Set X) {q p : X}
    (hE_chain : ∀ z ∈ E, Dynamics.IsChainControllable f q z)
    (happrox : ∀ ε > 0, ∀ k ≥ 1, ∃ (p' z : X),
      z ∈ E ∧ dist z p' < ε ∧ Dynamics.IsChainControllable f p' p) :
    Dynamics.IsChainControllable f q p := by
  intro ε hε k hk
  obtain ⟨p', z, hzE, hdist_zp', hp'p⟩ := happrox (ε / 2) (half_pos hε) k hk
  obtain ⟨n, hn, xs, us, ks, hxs0, hxsn, hks, hdist⟩ := hE_chain z hzE (ε / 2) (half_pos hε) k hk
  let xs' : Fin (n + 1) → X := Function.update xs (Fin.last n) p'
  have hchain_qp' : Dynamics.IsControllableChain f ε k q p' := by
    refine ⟨n, hn, xs', us, ks, ?_, ?_, hks, fun i ↦ ?_⟩
    · have h0_ne : (0 : Fin (n + 1)) ≠ Fin.last n := by
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      dsimp [xs']
      rw [Function.update_of_ne h0_ne, hxs0]
    · dsimp [xs']
      rw [Function.update_self]
    · have hcs_ne : i.castSucc ≠ Fin.last n := by
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      have hcs : xs' i.castSucc = xs i.castSucc := Function.update_of_ne hcs_ne _ _
      rw [hcs]
      by_cases hsc : i.succ = Fin.last n
      · have hsc' : xs' i.succ = p' := by
          dsimp [xs']
          rw [hsc, Function.update_self]
        rw [hsc']
        calc
          dist (Dynamics.biTrajectory f (xs i.castSucc) (us i) (ks i)) p'
              ≤ dist (Dynamics.biTrajectory f (xs i.castSucc) (us i) (ks i)) z + dist z p' :=
                dist_triangle _ _ _
          _ = dist (Dynamics.biTrajectory f (xs i.castSucc) (us i) (ks i)) (xs i.succ) +
                dist z p' := by rw [hsc, hxsn]
          _ < ε / 2 + ε / 2 := add_lt_add (hdist i) hdist_zp'
          _ = ε := add_halves ε
      · have hsc' : xs' i.succ = xs i.succ := Function.update_of_ne hsc _ _
        rw [hsc']
        exact lt_trans (hdist i) (half_lt_self hε)
  exact hchain_qp'.trans (hp'p ε hε k hk)

/-- Contractive collar barrier: if a fiber-preserving map $f$ on `AffTwoPos` leaves the strip
$\{(x, y) \mid L_b(x) \le y \le U_b(x)\}$ forward invariant and contracts vertical excursions
outside the strip at rate $r \in [0, 1)$, and if $L_b, U_b$ are Lipschitz on $\mathbb{R}_+$, then
no point inside the strip can chain-reach any point outside it. -/
theorem not_isChainControllable_outside_collar {U : Type*}
    (f : U → AffTwoPos ≃ AffTwoPos)
    (hf_fst : ∀ (p : AffTwoPos) (u : ℤ → U) (T : ℕ), (Dynamics.biTrajectory f p u T).1 = p.1)
    (L_b U_b : ℝ → ℝ)
    {L : ℝ} (hL : 0 ≤ L)
    (hU_lip : ∀ x₁ x₂ : PosReal, |U_b x₁.1 - U_b x₂.1| ≤ L * |x₁.1 - x₂.1|)
    (hL_lip : ∀ x₁ x₂ : PosReal, |L_b x₁.1 - L_b x₂.1| ≤ L * |x₁.1 - x₂.1|)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hinv : ∀ (s : PosReal) (y' : ℝ) (u : ℤ → U) (T : ℕ),
      L_b s.1 ≤ y' → y' ≤ U_b s.1 →
      L_b s.1 ≤ (Dynamics.biTrajectory f ⟨s, y'⟩ u T).2 ∧
        (Dynamics.biTrajectory f ⟨s, y'⟩ u T).2 ≤ U_b s.1)
    (hhi : ∀ (s : PosReal) (y' : ℝ) (u : ℤ → U) (T : ℕ),
      U_b s.1 < y' →
      (Dynamics.biTrajectory f ⟨s, y'⟩ u T).2 ≤ U_b s.1 + r ^ T * (y' - U_b s.1) ∧
        L_b s.1 - r ^ T * (y' - U_b s.1) ≤ (Dynamics.biTrajectory f ⟨s, y'⟩ u T).2)
    (hlo : ∀ (s : PosReal) (y' : ℝ) (u : ℤ → U) (T : ℕ),
      y' < L_b s.1 →
      L_b s.1 - r ^ T * (L_b s.1 - y') ≤ (Dynamics.biTrajectory f ⟨s, y'⟩ u T).2 ∧
        (Dynamics.biTrajectory f ⟨s, y'⟩ u T).2 ≤ U_b s.1 + r ^ T * (L_b s.1 - y'))
    {p₀ : AffTwoPos} (hp₀ : L_b p₀.1.1 ≤ p₀.2 ∧ p₀.2 ≤ U_b p₀.1.1)
    {q : AffTwoPos} (hq : ¬ (L_b q.1.1 ≤ q.2 ∧ q.2 ≤ U_b q.1.1)) :
    ¬ Dynamics.IsChainControllable f p₀ q := by
  intro hchain
  let gap : ℝ := max (q.2 - U_b q.1.1) (L_b q.1.1 - q.2)
  have hgap_pos : 0 < gap := by
    by_cases h1 : U_b q.1.1 < q.2
    · exact lt_of_lt_of_le (sub_pos.mpr h1) (le_max_left _ _)
    · push Not at h1
      have h2 : q.2 < L_b q.1.1 := by
        by_contra h2'
        push Not at h2'
        exact hq ⟨h2', h1⟩
      exact lt_of_lt_of_le (sub_pos.mpr h2) (le_max_right _ _)
  let δ : ℝ := gap / (4 * (L + 2))
  have hδ_pos : 0 < δ := by positivity
  let W : ℝ := 2 * δ * (L + 1)
  have hW_pos : 0 < W := by positivity
  have hW_lt_gap : W < gap := by
    have hL2 : (0 : ℝ) < 4 * (L + 2) := by linarith
    have heq : W = 2 * gap * (L + 1) / (4 * (L + 2)) := by dsimp [W, δ]; ring
    rw [heq, div_lt_iff₀ hL2]
    nlinarith
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have htendW : Filter.Tendsto (fun T : ℕ ↦ r ^ T * W) Filter.atTop (nhds 0) := by
    simpa using htend.mul_const W
  rw [Metric.tendsto_atTop] at htendW
  obtain ⟨k₀, hk₀⟩ := htendW δ hδ_pos
  let k : ℕ := max k₀ 1
  obtain ⟨n, _, xs, us, ks, hxs0, hxsn, hks, hdist⟩ := hchain δ hδ_pos k (le_max_right _ _)
  let S : Set AffTwoPos :=
    {p | L_b p.1.1 - W ≤ p.2 ∧ p.2 ≤ U_b p.1.1 + W}
  have hstep : ∀ i : Fin n, xs i.castSucc ∈ S → xs i.succ ∈ S := by
    intro i hi
    let p := xs i.castSucc
    let p' := xs i.succ
    let z := Dynamics.biTrajectory f p (us i) (ks i)
    have hz_fst : z.1 = p.1 := hf_fst p (us i) (ks i)
    have hdist_i : dist z p' < δ := hdist i
    have hfst_diff : |p.1.1 - p'.1.1| < δ := by
      rw [← hz_fst]
      exact lt_of_le_of_lt (abs_fst_sub_le_dist z p') hdist_i
    have hsnd_diff : |z.2 - p'.2| < δ :=
      lt_of_le_of_lt (abs_snd_sub_le_dist z p') hdist_i
    have hU_shift : |U_b p.1.1 - U_b p'.1.1| ≤ L * δ :=
      (hU_lip p.1 p'.1).trans (mul_le_mul_of_nonneg_left hfst_diff.le hL)
    have hL_shift : |L_b p.1.1 - L_b p'.1.1| ≤ L * δ :=
      (hL_lip p.1 p'.1).trans (mul_le_mul_of_nonneg_left hfst_diff.le hL)
    have hrW : r ^ ks i * W < δ := by
      have h := hk₀ (ks i) (le_trans (le_max_left k₀ 1) (hks i))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hr0 _) hW_pos.le)] at h
      exact h
    have hz_bounds : L_b p.1.1 - δ ≤ z.2 ∧ z.2 ≤ U_b p.1.1 + δ := by
      by_cases hgt : U_b p.1.1 < p.2
      · obtain ⟨hz1, hz2⟩ := hhi p.1 p.2 (us i) (ks i) hgt
        have hex : p.2 - U_b p.1.1 ≤ W := by linarith [hi.2]
        have hr_ex : r ^ ks i * (p.2 - U_b p.1.1) < δ :=
          lt_of_le_of_lt (mul_le_mul_of_nonneg_left hex (pow_nonneg hr0 _)) hrW
        exact ⟨by linarith, by linarith⟩
      · push Not at hgt
        by_cases hlt : p.2 < L_b p.1.1
        · obtain ⟨hz1, hz2⟩ := hlo p.1 p.2 (us i) (ks i) hlt
          have hdef : L_b p.1.1 - p.2 ≤ W := by linarith [hi.1]
          have hr_def : r ^ ks i * (L_b p.1.1 - p.2) < δ :=
            lt_of_le_of_lt (mul_le_mul_of_nonneg_left hdef (pow_nonneg hr0 _)) hrW
          exact ⟨by linarith, by linarith⟩
        · push Not at hlt
          obtain ⟨hz1, hz2⟩ := hinv p.1 p.2 (us i) (ks i) hlt hgt
          exact ⟨by linarith, by linarith⟩
    have hL_abs := abs_le.mp hL_shift
    have hU_abs := abs_le.mp hU_shift
    have hsnd_abs := abs_le.mp hsnd_diff.le
    have hL2 : L * δ + 2 * δ ≤ W := by
      dsimp [W]
      nlinarith
    refine ⟨?_, ?_⟩
    · change L_b p'.1.1 - W ≤ p'.2
      linarith [hz_bounds.1, hL_abs.1, hsnd_abs.2]
    · change p'.2 ≤ U_b p'.1.1 + W
      linarith [hz_bounds.2, hU_abs.2, hsnd_abs.1]
  have hall : ∀ m : ℕ, (hm : m ≤ n) → xs ⟨m, Nat.lt_succ_of_le hm⟩ ∈ S := by
    intro m
    induction m with
    | zero =>
      intro _
      have h0 : xs ⟨0, Nat.lt_succ_of_le (Nat.zero_le n)⟩ = p₀ := hxs0
      rw [h0]
      exact ⟨by linarith [hp₀.1], by linarith [hp₀.2]⟩
    | succ m ih =>
      intro hm
      have hprev := ih (Nat.le_of_succ_le hm)
      exact hstep ⟨m, Nat.lt_of_succ_le hm⟩ hprev
  have hqS : q ∈ S := by
    have hlast := hall n le_rfl
    have hlast_eq : xs ⟨n, Nat.lt_succ_self n⟩ = q := hxsn
    rwa [hlast_eq] at hlast
  have hgap_le : gap ≤ W :=
    max_le (by linarith [hqS.2]) (by linarith [hqS.1])
  linarith

end Papers.arxiv_2304_08705
