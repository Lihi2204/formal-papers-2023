module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentina Breschi, Simone Formentin,
   Alberto Leva, "Model predictive control with dynamic move blocking", arXiv:2308.07854 (v1),
   https://arxiv.org/abs/2308.07854. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07854.Defs

/-!
# Structural Properties of Dynamic Move Blocking MPC (`arXiv:2308.07854v1`)

Formalizes the structural lemmas of Section 3.1 of Breschi, Formentin, and Leva,
*Model predictive control with dynamic move blocking* (`arXiv:2308.07854v1`):

- **Lemma 1** (Equivalence with reduced-horizon MPC): cost splitting, minimizer equivalence, and
  optimal-value equality between the blocked MPC problem (eq. (6)) and the reduced-horizon MPC
  problem (eq. (8)).
- **Lemma 2** (`\label{lemma3}`, Sub-optimality of MPC-DMB): `V_N(x) ≤ V_N^{DMB}(x)` via
  Bellman's optimality principle, together with monotonicity in the blocking horizon along a
  shared prefix (`prefixOptValue_mono`) and under prefix alignment (`dmbOptValue_mono_of_prefix_eq`)
  (Remark 2).
- **Lemma 3** (`\label{lemma:ranking}`, partial): unconditional lower bounds
  `V_∞(x) ≤ V_∞^{μ_N}(x)` and `V_∞(x) ≤ V_∞^{μ_N^{DMB}}(x)`. Both the second inequality
  `V_∞^{μ_N}(x) ≤ V_∞^{μ_N^{DMB}}(x)` of Lemma `\ref{lemma:ranking}` and Remark 3 (eq. (24)) fail
  in general; see `Counterexamples.lean` and `README.md`.
- **Remark 1 & Algorithm 1** (Steps 3 and 5): full-horizon blocking identity `dmbOptValue_self`,
  minimizer reduction for blocked sequences `isMinOn_blocked_iff_reduced_of_isBlocked`,
  first-action Bellman optimality extraction `isMinOn_first_of_isMinOn_finiteCost_succ`, and the
  applied `(N_B + 1)`-step control sequence `dmbAlgAppliedControl` matching `dmbControlSeq` on
  `k ≤ N_B`.

## Main declarations

- `Papers.arxiv_2308_07854.finiteCost_blocked_eq`
- `Papers.arxiv_2308_07854.isMinOn_blocked_iff_reduced`
- `Papers.arxiv_2308_07854.isMinOn_blocked_iff_reduced_of_isBlocked`
- `Papers.arxiv_2308_07854.sInf_blocked_eq_dmbOptValue`
- `Papers.arxiv_2308_07854.dmbOptValue_self`
- `Papers.arxiv_2308_07854.optValue_le_prefix_add_optValue`
- `Papers.arxiv_2308_07854.optValue_le_dmbOptValue`
- `Papers.arxiv_2308_07854.prefixOptValue_mono`
- `Papers.arxiv_2308_07854.dmbOptValue_mono_of_prefix_eq`
- `Papers.arxiv_2308_07854.infOptValue_le_rh_infCost`
- `Papers.arxiv_2308_07854.infOptValue_le_dmb_infCost`
- `Papers.arxiv_2308_07854.isMinOn_first_of_isMinOn_finiteCost_succ`
- `Papers.arxiv_2308_07854.dmbAlgAppliedControl`
- `Papers.arxiv_2308_07854.dmbAlgAppliedControl_eq_dmbControlSeq`
-/

@[expose] public section

namespace Papers.arxiv_2308_07854

open scoped ENNReal

section ReducedHorizonEquivalence

variable {X U : Type*}

/-- **Lemma 1 (cost splitting)**: for any control sequence `u` obeying the blocking constraint
`IsBlockedControl N N_B u_tilde u` with `N_B ≤ N`, the `N`-step cost decomposes into the fixed
blocked prefix cost `δ(x)` plus the `(N - N_B)`-step cost starting from the predicted state
`x_{N_B}` under the shifted tail `j ↦ u (N_B + j)`. -/
theorem finiteCost_blocked_eq {f : X → U → X} {ℓ : X → U → ℝ} {N N_B : ℕ} (hN : N_B ≤ N)
    {u_tilde u : ℕ → U} (hu : IsBlockedControl N N_B u_tilde u) (x : X) :
    finiteCost f ℓ N x u =
      blockedCost f ℓ N N_B u_tilde x +
        finiteCost f ℓ (N - N_B) (predictedState f N N_B u_tilde x) (fun j ↦ u (N_B + j)) := by
  have hsplit : N = N_B + (N - N_B) := (Nat.add_sub_of_le hN).symm
  conv_lhs => rw [hsplit]
  rw [finiteCost_add]
  have hpre : finiteCost f ℓ N_B x u = blockedCost f ℓ N N_B u_tilde x :=
    finiteCost_congr_control fun k hk ↦ hu k hk
  have hst : openLoopState f x u N_B = predictedState f N N_B u_tilde x :=
    openLoopState_congr_control fun k hk ↦ hu k hk
  rw [hpre, hst]

/-- **Lemma 1 (Equivalence of minimizers)**: for `N_B ≤ N`, a tail sequence `v : ℕ → U` minimizes
the reduced-horizon MPC problem (eq. (8)) from `x_{N_B}` if and only if its concatenation with
the blocked prefix minimizes the blocked MPC problem (eq. (6)) from `x`. -/
theorem isMinOn_blocked_iff_reduced {f : X → U → X} {ℓ : X → U → ℝ} {N N_B : ℕ} (hN : N_B ≤ N)
    (u_tilde : ℕ → U) (x : X) (v : ℕ → U) :
    IsMinOn (finiteCost f ℓ N x) { u | IsBlockedControl N N_B u_tilde u }
        (concatControl N_B (blockedPrefix N N_B u_tilde) v) ↔
      IsMinOn (finiteCost f ℓ (N - N_B) (predictedState f N N_B u_tilde x)) Set.univ v := by
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_ofPred_eq, Set.mem_univ,
    true_implies]
  have hcat_blk :
      IsBlockedControl N N_B u_tilde (concatControl N_B (blockedPrefix N N_B u_tilde) v) :=
    isBlockedControl_concatControl N N_B u_tilde v
  have hcat_cost :
      finiteCost f ℓ N x (concatControl N_B (blockedPrefix N N_B u_tilde) v) =
        blockedCost f ℓ N N_B u_tilde x +
          finiteCost f ℓ (N - N_B) (predictedState f N N_B u_tilde x) v := by
    rw [finiteCost_blocked_eq hN hcat_blk]
    congr 2
    funext j
    exact concatControl_add N_B (blockedPrefix N N_B u_tilde) v j
  constructor
  · intro hmin w
    have hw_blk :
        IsBlockedControl N N_B u_tilde (concatControl N_B (blockedPrefix N N_B u_tilde) w) :=
      isBlockedControl_concatControl N N_B u_tilde w
    have hw_cost :
        finiteCost f ℓ N x (concatControl N_B (blockedPrefix N N_B u_tilde) w) =
          blockedCost f ℓ N N_B u_tilde x +
            finiteCost f ℓ (N - N_B) (predictedState f N N_B u_tilde x) w := by
      rw [finiteCost_blocked_eq hN hw_blk]
      congr 2
      funext j
      exact concatControl_add N_B (blockedPrefix N N_B u_tilde) w j
    have hle := hmin _ hw_blk
    linarith
  · intro hmin u hu
    rw [hcat_cost, finiteCost_blocked_eq hN hu]
    exact add_le_add_right (hmin (fun j ↦ u (N_B + j))) _

/-- **Lemma 1 (Equivalence of minimizers for an arbitrary blocked sequence)**: for `N_B ≤ N`,
a control sequence `u` satisfying `IsBlockedControl N N_B u_tilde u` minimizes the blocked MPC
problem (eq. (6)) from `x` if and only if its shifted tail `j ↦ u (N_B + j)` minimizes the
reduced-horizon MPC problem (eq. (8)) from `x_{N_B}`. -/
theorem isMinOn_blocked_iff_reduced_of_isBlocked {f : X → U → X} {ℓ : X → U → ℝ} {N N_B : ℕ}
    (hN : N_B ≤ N) {u_tilde u : ℕ → U} (hu : IsBlockedControl N N_B u_tilde u) (x : X) :
    IsMinOn (finiteCost f ℓ N x) { w | IsBlockedControl N N_B u_tilde w } u ↔
      IsMinOn (finiteCost f ℓ (N - N_B) (predictedState f N N_B u_tilde x)) Set.univ
        (fun j ↦ u (N_B + j)) := by
  have hcongr : ∀ k < N, u k =
      concatControl N_B (blockedPrefix N N_B u_tilde) (fun j ↦ u (N_B + j)) k := by
    intro k _
    by_cases hk : k < N_B
    · rw [concatControl_of_lt hk, blockedPrefix_apply, hu k hk]
    · have hle : N_B ≤ k := Nat.not_lt.mp hk
      simp [concatControl_def, hk, Nat.add_sub_of_le hle]
  have hcost : finiteCost f ℓ N x u =
      finiteCost f ℓ N x
        (concatControl N_B (blockedPrefix N N_B u_tilde) (fun j ↦ u (N_B + j))) :=
    finiteCost_congr_control hcongr
  have hiff :
      IsMinOn (finiteCost f ℓ N x) { w | IsBlockedControl N N_B u_tilde w } u ↔
        IsMinOn (finiteCost f ℓ N x) { w | IsBlockedControl N N_B u_tilde w }
          (concatControl N_B (blockedPrefix N N_B u_tilde) (fun j ↦ u (N_B + j))) := by
    simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, hcost]
  exact hiff.trans (isMinOn_blocked_iff_reduced hN u_tilde x (fun j ↦ u (N_B + j)))

/-- **Lemma 1 (Optimal-value identity)**: for `N_B ≤ N`, the optimal value of the blocked MPC
problem (eq. (6)) equals `V_N^{DMB}(x) = δ(x) + V_{N - N_B}(x_{N_B})`. -/
theorem sInf_blocked_eq_dmbOptValue {f : X → U → X} {ℓ : X → U → ℝ}
    (hℓ : ∀ x u, 0 ≤ ℓ x u) {N N_B : ℕ} (hN : N_B ≤ N) (u_tilde : ℕ → U) (x : X) :
    sInf (finiteCost f ℓ N x '' { u | IsBlockedControl N N_B u_tilde u }) =
      dmbOptValue f ℓ N N_B u_tilde x := by
  have : Nonempty U := ⟨u_tilde 0⟩
  have hne : (finiteCost f ℓ N x '' { u | IsBlockedControl N N_B u_tilde u }).Nonempty := by
    refine ⟨finiteCost f ℓ N x (concatControl N_B (blockedPrefix N N_B u_tilde) u_tilde), ?_⟩
    exact ⟨_, isBlockedControl_concatControl N N_B u_tilde u_tilde, rfl⟩
  have hbdd : BddBelow (finiteCost f ℓ N x '' { u | IsBlockedControl N N_B u_tilde u }) :=
    ⟨0, by rintro _ ⟨u, _, rfl⟩; exact finiteCost_nonneg hℓ N x u⟩
  apply le_antisymm
  · rw [dmbOptValue_def]
    have hle :
        sInf (finiteCost f ℓ N x '' { u | IsBlockedControl N N_B u_tilde u }) -
            blockedCost f ℓ N N_B u_tilde x ≤
          optValue f ℓ (N - N_B) (predictedState f N N_B u_tilde x) := by
      apply le_optValue
      intro v
      have hv_mem :
          finiteCost f ℓ N x (concatControl N_B (blockedPrefix N N_B u_tilde) v) ∈
            finiteCost f ℓ N x '' { u | IsBlockedControl N N_B u_tilde u } :=
        ⟨_, isBlockedControl_concatControl N N_B u_tilde v, rfl⟩
      have hcost :
          finiteCost f ℓ N x (concatControl N_B (blockedPrefix N N_B u_tilde) v) =
            blockedCost f ℓ N N_B u_tilde x +
              finiteCost f ℓ (N - N_B) (predictedState f N N_B u_tilde x) v := by
        rw [finiteCost_blocked_eq hN (isBlockedControl_concatControl N N_B u_tilde v)]
        congr 2
        funext j
        exact concatControl_add N_B (blockedPrefix N N_B u_tilde) v j
      have hcs := csInf_le hbdd hv_mem
      linarith
    linarith
  · apply le_csInf hne
    rintro _ ⟨u, hu, rfl⟩
    rw [finiteCost_blocked_eq hN hu, dmbOptValue_def]
    exact add_le_add_right
      (optValue_le_finiteCost hℓ (N - N_B) (predictedState f N N_B u_tilde x) _) _

/-- **Remark 1 (Full-horizon blocking case `N_B = N`)**: when all `N` steps are blocked along
`u_tilde`, the reduced horizon `N - N = 0` contributes zero cost and `V_N^{DMB}(x)` reduces to
the open-loop blocked prefix cost `δ(x)`. -/
theorem dmbOptValue_self {f : X → U → X} {ℓ : X → U → ℝ} [Nonempty U] (N : ℕ)
    (u_tilde : ℕ → U) (x : X) :
    dmbOptValue f ℓ N N u_tilde x = blockedCost f ℓ N N u_tilde x := by
  simp [dmbOptValue_def]

end ReducedHorizonEquivalence

section FiniteHorizonSuboptimality

variable {X U : Type*}

/-- Iterated Bellman sub-optimality bound: fixing any `m`-step prefix `w` (with `m ≤ N`) and
optimizing the remaining `N - m` steps yields a total cost at least `V_N(x)`. -/
theorem optValue_le_prefix_add_optValue {f : X → U → X} {ℓ : X → U → ℝ}
    (hℓ : ∀ x u, 0 ≤ ℓ x u) {m N : ℕ} (hmN : m ≤ N) (w : ℕ → U) (x : X) :
    optValue f ℓ N x ≤
      finiteCost f ℓ m x w + optValue f ℓ (N - m) (openLoopState f x w m) := by
  have : Nonempty U := ⟨w 0⟩
  induction m generalizing N x w with
  | zero =>
    simp [finiteCost_zero, openLoopState_zero]
  | succ m ih =>
    obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    have hmN' : m ≤ N' := Nat.le_of_succ_le_succ hmN
    have hstep : optValue f ℓ (N' + 1) x ≤ ℓ x (w 0) + optValue f ℓ N' (f x (w 0)) :=
      optValue_succ_le hℓ N' x (w 0)
    have hih := ih hmN' (fun k ↦ w (k + 1)) (f x (w 0))
    have hst : openLoopState f x w (m + 1) =
        openLoopState f (f x (w 0)) (fun k ↦ w (k + 1)) m := by
      have h1 : openLoopState f x w 1 = f x (w 0) := rfl
      have h := openLoopState_add f x w 1 m
      rw [Nat.add_comm 1 m, h1] at h
      exact h.trans (openLoopState_congr_control fun t _ ↦ by rw [Nat.add_comm])
    rw [finiteCost_succ, Nat.succ_sub_succ, hst]
    linarith

/-- **Lemma 2 (`\label{lemma3}`, Sub-optimality of MPC-DMB)**: for any `N_B ≤ N` (in particular
`1 ≤ N_B ≤ N`) and any state `x ∈ X`, `V_N(x) ≤ V_N^{DMB}(x)`. -/
theorem optValue_le_dmbOptValue {f : X → U → X} {ℓ : X → U → ℝ}
    (hℓ : ∀ x u, 0 ≤ ℓ x u) {N N_B : ℕ} (hN : N_B ≤ N) (u_tilde : ℕ → U) (x : X) :
    optValue f ℓ N x ≤ dmbOptValue f ℓ N N_B u_tilde x := by
  rw [dmbOptValue_def, blockedCost_def, predictedState_def]
  exact optValue_le_prefix_add_optValue hℓ hN (blockedPrefix N N_B u_tilde) x

/-- **Remark 2 (Prefix-blocking monotonicity)**: comparing blocking `N₁ ≤ N₂ ≤ N` steps along a
shared prefix `w`, fixing more steps of `w` before optimizing the remaining horizon cannot
decrease the finite-horizon optimal value. -/
theorem prefixOptValue_mono {f : X → U → X} {ℓ : X → U → ℝ}
    (hℓ : ∀ x u, 0 ≤ ℓ x u) {N₁ N₂ N : ℕ} (h12 : N₁ ≤ N₂) (h2N : N₂ ≤ N)
    (w : ℕ → U) (x : X) :
    finiteCost f ℓ N₁ x w + optValue f ℓ (N - N₁) (openLoopState f x w N₁) ≤
      finiteCost f ℓ N₂ x w + optValue f ℓ (N - N₂) (openLoopState f x w N₂) := by
  have hsplit : N₂ = N₁ + (N₂ - N₁) := (Nat.add_sub_of_le h12).symm
  have hsub : N₂ - N₁ ≤ N - N₁ := Nat.sub_le_sub_right h2N N₁
  have hrem : (N - N₁) - (N₂ - N₁) = N - N₂ := by omega
  have hbell := optValue_le_prefix_add_optValue (f := f) hℓ hsub (fun k ↦ w (N₁ + k))
    (openLoopState f x w N₁)
  rw [hrem, ← openLoopState_add, ← hsplit] at hbell
  have hcost : finiteCost f ℓ N₂ x w =
      finiteCost f ℓ N₁ x w +
        finiteCost f ℓ (N₂ - N₁) (openLoopState f x w N₁) (fun k ↦ w (N₁ + k)) := by
    conv_lhs => rw [hsplit]
    exact finiteCost_add f ℓ N₁ (N₂ - N₁) x w
  linarith

/-- **Remark 2 (The role of `N_B` for suboptimality, repaired under prefix alignment)**:
for `N₁ ≤ N₂ ≤ N`, if the `N₁`-step blocked prefix of `u_tilde₁` agrees with the first `N₁`
steps of the `N₂`-step blocked prefix of `u_tilde₂`, then
`V_N^{DMB,(1)}(x) ≤ V_N^{DMB,(2)}(x)`. (Without prefix alignment, changing `N_B` with a fixed
`u_tilde` shifts the suffix index `N - N_B` and monotonicity can fail; see
`counterexample_remark2` in `Counterexamples.lean` and `README.md`.) -/
theorem dmbOptValue_mono_of_prefix_eq {f : X → U → X} {ℓ : X → U → ℝ}
    (hℓ : ∀ x u, 0 ≤ ℓ x u) {N₁ N₂ N : ℕ} (h12 : N₁ ≤ N₂) (h2N : N₂ ≤ N)
    {u₁ u₂ : ℕ → U}
    (hpre : ∀ k < N₁, blockedPrefix N N₁ u₁ k = blockedPrefix N N₂ u₂ k) (x : X) :
    dmbOptValue f ℓ N N₁ u₁ x ≤ dmbOptValue f ℓ N N₂ u₂ x := by
  rw [dmbOptValue_def, dmbOptValue_def, blockedCost_def, blockedCost_def,
    predictedState_def, predictedState_def,
    finiteCost_congr_control hpre, openLoopState_congr_control hpre]
  exact prefixOptValue_mono hℓ h12 h2N (blockedPrefix N N₂ u₂) x

end FiniteHorizonSuboptimality

section InfiniteHorizonRanking

variable {X U : Type*}

/-- **Lemma 3 (`\label{lemma:ranking}`, first inequality)**: the infinite-horizon optimal value
function `V_∞(x)` lower-bounds the infinite-horizon cost `V_∞^{μ_N}(x)` of any receding-horizon
feedback law `μ_N`. -/
theorem infOptValue_le_rh_infCost (f : X → U → X) (ℓ : X → U → ℝ) (μ_N : X → U) (x : X) :
    infOptValue f ℓ x ≤ closedLoopInfCost f ℓ μ_N x :=
  infOptValue_le_closedLoopInfCost f ℓ μ_N x

/-- **Lemma 3 (`\label{lemma:ranking}`, DMB lower bound)**: the infinite-horizon optimal value
function `V_∞(x)` lower-bounds the infinite-horizon MPC-DMB cost `V_∞^{μ_N^{DMB}}(x)`. -/
theorem infOptValue_le_dmb_infCost {f : X → U → X} {ℓ : X → U → ℝ} (hℓ : ∀ x u, 0 ≤ ℓ x u)
    (N N_B : ℕ) (u_tilde : ℕ → U) (μ_red : X → U) (x : X) :
    infOptValue f ℓ x ≤ dmbInfCost f ℓ N N_B u_tilde μ_red x := by
  rw [← infCost_dmbControlSeq_eq_dmbInfCost hℓ]
  exact infOptValue_le_infCost f ℓ x (dmbControlSeq f N N_B u_tilde μ_red x)

end InfiniteHorizonRanking

section AlgorithmOne

variable {X U : Type*}

/-- **Algorithm 1 Step 3 (First-action optimality extraction, eq. (7b))**: if `u_red` is an
optimal `(M + 1)`-step control sequence from state `y`, then its first control action `u_red 0`
minimizes the one-step Bellman objective `u₀ ↦ V_M(f(y, u₀)) + ℓ(y, u₀)`. -/
theorem isMinOn_first_of_isMinOn_finiteCost_succ {f : X → U → X} {ℓ : X → U → ℝ}
    (hℓ : ∀ x u, 0 ≤ ℓ x u) {M : ℕ} {y : X} {u_red : ℕ → U}
    (hmin : IsMinOn (finiteCost f ℓ (M + 1) y) Set.univ u_red) :
    IsMinOn (fun u₀ : U ↦ optValue f ℓ M (f y u₀) + ℓ y u₀) Set.univ (u_red 0) := by
  have : Nonempty U := ⟨u_red 0⟩
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_univ,
    true_implies] at hmin ⊢
  intro u₀
  have hlhs : optValue f ℓ M (f y (u_red 0)) + ℓ y (u_red 0) ≤
      finiteCost f ℓ (M + 1) y u_red := by
    rw [finiteCost_succ]
    have hle := optValue_le_finiteCost (f := f) hℓ M (f y (u_red 0)) (fun k ↦ u_red (k + 1))
    linarith
  have hrhs : finiteCost f ℓ (M + 1) y u_red - ℓ y u₀ ≤ optValue f ℓ M (f y u₀) := by
    apply le_optValue
    intro v
    let w : ℕ → U := fun k ↦ Nat.casesOn k u₀ v
    have hcost : finiteCost f ℓ (M + 1) y w = ℓ y u₀ + finiteCost f ℓ M (f y u₀) v := by
      rw [finiteCost_succ]
      rfl
    have hw := hmin w
    linarith
  linarith

/-- Control sequence applied during the `N_B + 1` steps of Algorithm 1 Step 5: the blocked prefix
`u_tilde(N - N_B + k)` for `k < N_B`, followed by the reduced-horizon feedback action `a_next` at
step `k = N_B` (and for `k ≥ N_B`). -/
def dmbAlgAppliedControl (N N_B : ℕ) (u_tilde : ℕ → U) (a_next : U) (k : ℕ) : U :=
  if k < N_B then blockedPrefix N N_B u_tilde k else a_next

/-- Definitional identity for `dmbAlgAppliedControl`. -/
theorem dmbAlgAppliedControl_def (N N_B : ℕ) (u_tilde : ℕ → U) (a_next : U) :
    dmbAlgAppliedControl N N_B u_tilde a_next =
      fun k ↦ if k < N_B then blockedPrefix N N_B u_tilde k else a_next := rfl

/-- Blocked-prefix evaluation of `dmbAlgAppliedControl` for `k < N_B`. -/
@[simp]
lemma dmbAlgAppliedControl_of_lt {N N_B : ℕ} {u_tilde : ℕ → U} {a_next : U} {k : ℕ}
    (hk : k < N_B) :
    dmbAlgAppliedControl N N_B u_tilde a_next k = blockedPrefix N N_B u_tilde k := by
  simp [dmbAlgAppliedControl, hk]

/-- Post-blocking evaluation of `dmbAlgAppliedControl` at `k = N_B`. -/
@[simp]
lemma dmbAlgAppliedControl_at (N N_B : ℕ) (u_tilde : ℕ → U) (a_next : U) :
    dmbAlgAppliedControl N N_B u_tilde a_next N_B = a_next := by
  simp [dmbAlgAppliedControl]

/-- **Algorithm 1 Step 5**: over the `N_B + 1` executed steps `k ≤ N_B`, applying
`dmbAlgAppliedControl` with `a_next = μ_red(x_{N_B})` coincides pointwise with `dmbControlSeq`. -/
theorem dmbAlgAppliedControl_eq_dmbControlSeq (f : X → U → X) (N N_B : ℕ) (u_tilde : ℕ → U)
    (μ_red : X → U) (x : X) {k : ℕ} (hk : k ≤ N_B) :
    dmbAlgAppliedControl N N_B u_tilde (μ_red (predictedState f N N_B u_tilde x)) k =
      dmbControlSeq f N N_B u_tilde μ_red x k := by
  rcases Nat.lt_or_eq_of_le hk with hlt | heq
  · rw [dmbAlgAppliedControl_of_lt hlt, dmbControlSeq_def, concatControl_of_lt hlt]
  · subst k
    rw [dmbAlgAppliedControl_at, dmbControlSeq_def]
    have hcat := concatControl_add N_B (blockedPrefix N N_B u_tilde)
      (closedLoopControl f μ_red (predictedState f N N_B u_tilde x)) 0
    rw [Nat.add_zero] at hcat
    rw [hcat, closedLoopControl_apply, closedLoopState_zero]

end AlgorithmOne

end Papers.arxiv_2308_07854
