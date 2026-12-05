module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyan Dai, Claudio De Persis, Nima
   Monshizadeh, Pietro Tesi, "Data-driven control of nonlinear systems from input-output data",
   arXiv:2309.09208 (v1), https://arxiv.org/abs/2309.09208v1, DOI:
   https://doi.org/10.1109/CDC49753.2023.10384071. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09208.AuxiliarySystem
public import Mathlib.Data.Matrix.Block

/-!
# Dynamic Extension, Dictionary Parameterization, and Data-Dependent Representation

This module formalizes Section III.A–III.C (`\label{sec:control-design}`, lines 348–843) of
`arXiv:2309.09208v1`:

1. **Dynamic extension by a chain of integrators**:
   the Brunovsky shift-register chain `IsIntegratorChainTrajectory` ($\xi^+ = A_c \xi + B_c u$ in
   equation `(9)`), its deadbeat window reconstruction after $N$ steps
   (`IsIntegratorChainTrajectory.eq_windowVec_of_ge_add`), the dynamically extended auxiliary
   system `(10)`, and input-output equivalence
   `extendedAuxSystem_equivalence` once initialized at
   $(w(\overline{k}), \xi(\overline{k})) = (y_{[\overline{k} - N, \overline{k} - 1]},
   u_{[\overline{k} - N, \overline{k} - 1]})$.
2. **Dictionary parameterization and control law (Section III.B)**:
   the extended domain `InExtendedDomain` ($\xi \in \mathcal{U}^N$ and
   $w \in \Phi_N(\mathcal{X}, \xi_{[0, N - 2]})$), the structured dictionary vector
   `dictionaryVec` ($Z(w, \xi) = [w^\top, \xi^\top, Q(w, \xi)^\top]^\top$), Assumption 2
   (`IsDictionarySpanOn`), the block matrices `extendedA`,
   `extendedB1`, `extendedB2` in equation `(11)`, the feedback control law `feedbackControl`
   ($u = \kappa Z(w, \xi)$ in equation `(12)`), and equivalence between the actual extended
   closed-loop step `(19)` and the dictionary closed-loop step `(13)` on the extended domain.
3. **Dataset matrices, multiple experiments, and Lemma 2 (Section III.C)**:
   Assumption 3 (`IsDatasetInDomain`), the single-
   and multi-experiment data matrices $Y_0, V_0, Y_1, V_1, Q_0, U_0$ in equation `(14)` and
   Remark 1, the data matrix identity `(15)`, and Lemma 2
   rewriting the closed-loop dynamics as
   $[w^+; \xi^+] = M [w; \xi] + N Q(w, \xi)$ with $M = \mathcal{X}_1 G_1$ and
   $N = \mathcal{X}_1 G_2$.

## Main declarations

- `Papers.arxiv_2309_09208.IsIntegratorChainTrajectory`,
  `Papers.arxiv_2309_09208.IsIntegratorChainTrajectory.eq_windowVec_of_init`,
  `Papers.arxiv_2309_09208.IsIntegratorChainTrajectory.eq_windowVec_of_ge_add`,
  `Papers.arxiv_2309_09208.extendedAuxSystem_equivalence`.
- `Papers.arxiv_2309_09208.InExtendedDomain`,
  `Papers.arxiv_2309_09208.dictionaryVec`,
  `Papers.arxiv_2309_09208.IsDictionarySpanOn`,
  `Papers.arxiv_2309_09208.extendedA`, `Papers.arxiv_2309_09208.extendedB1`,
  `Papers.arxiv_2309_09208.extendedB2`,
  `Papers.arxiv_2309_09208.feedbackControl`,
  `Papers.arxiv_2309_09208.actualExtendedClosedLoopStep`,
  `Papers.arxiv_2309_09208.dictExtendedClosedLoopStep`,
  `Papers.arxiv_2309_09208.actualExtendedClosedLoopStep_eq_dictExtendedClosedLoopStep`.
- `Papers.arxiv_2309_09208.IsDatasetInDomain`,
  `Papers.arxiv_2309_09208.datasetMatrices_identity`,
  `Papers.arxiv_2309_09208.multiExperiment_datasetMatrices_identity`,
  `Papers.arxiv_2309_09208.dataDependent_closedLoop_repr`,
  `Papers.arxiv_2309_09208.actualExtendedClosedLoopStep_eq_dataDependent`.

## Source correspondence

- `root_31-03-2023.tex` (`arXiv:2309.09208v1`, Section III.A–III.C):
  - `\label{chain-integrators}`, `\label{nonl-eq-extended}` (lines 350–374):
    `IsIntegratorChainTrajectory`, `extendedAuxSystem_equivalence`.
  - `\label{asspt-dictionary}`,
    `\label{nonl-eq-extended-closed-loop-actual}` (lines 376–463):
    `InExtendedDomain`, `dictionaryVec`, `IsDictionarySpanOn`, `extendedA`, `extendedB1`,
    `extendedB2`, `feedbackControl`, `dictExtendedClosedLoopStep`,
    `actualExtendedClosedLoopStep_eq_dictExtendedClosedLoopStep`.
  - `\label{asspt:dataset-in-the-right-domain}`, `\label{rem.mult-experiments}` (lines 465–639):
    `IsDatasetInDomain`, `datasetY0`, `datasetV0`, `datasetY1`, `datasetV1`, `datasetQ0`,
    `datasetU0`, `datasetMatrices_identity`, `multiExperiment_datasetMatrices_identity`.
  - `\label{data-dependent-outp-feedback-repr}`, `\label{M-N}`
    (lines 642–843): `partitionMatrixG`, `IsRichDataFactorization`,
    `IsRichDataFactorization.proof_block_identities`, `closedLoopMatrixM`,
    `closedLoopMatrixN`, `dataDependent_closedLoop_repr`,
    `actualExtendedClosedLoopStep_eq_dataDependent`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_09208

open Matrix

/-! ### 1. Dynamic Extension by a Chain of Integrators (Section III.A) -/

/-- Predicate stating that $\xi : \mathbb{Z} \to \mathbb{R}^N$ satisfies the chain-of-integrators
dynamics $\xi(k + 1) = A_c \xi(k) + B_c s(k)$ for all $k \ge k_0$ driven by scalar signal
$s : \mathbb{Z} \to \mathbb{R}$ (equations `(9)` and `(20)`). -/
def IsIntegratorChainTrajectory (N : ℕ) (ξ : ℤ → (Fin N → ℝ)) (s : ℤ → ℝ) (k₀ : ℤ) : Prop :=
  ∀ k ≥ k₀, ξ (k + 1) = brunovskyA N *ᵥ ξ k + s k • brunovskyB N

/-- Definitional unfolding of `IsIntegratorChainTrajectory`. -/
theorem isIntegratorChainTrajectory_def (N : ℕ) (ξ : ℤ → (Fin N → ℝ)) (s : ℤ → ℝ) (k₀ : ℤ) :
    IsIntegratorChainTrajectory N ξ s k₀ =
      (∀ k ≥ k₀, ξ (k + 1) = brunovskyA N *ᵥ ξ k + s k • brunovskyB N) := rfl

@[simp, grind =]
lemma isIntegratorChainTrajectory_iff {N : ℕ} {ξ : ℤ → (Fin N → ℝ)} {s : ℤ → ℝ} {k₀ : ℤ} :
    IsIntegratorChainTrajectory N ξ s k₀ ↔
      ∀ k ≥ k₀, ξ (k + 1) = brunovskyA N *ᵥ ξ k + s k • brunovskyB N := Iff.rfl

/-- The true sliding window $k \mapsto s_{[k - N, k - 1]}$ satisfies the chain-of-integrators
dynamics for every starting time $k_0 \in \mathbb{Z}$. -/
theorem isIntegratorChainTrajectory_windowVec (N : ℕ) (s : ℤ → ℝ) (k₀ : ℤ) :
    IsIntegratorChainTrajectory N (fun k ↦ windowVec s (k - (N : ℤ)) N) s k₀ := by
  intro k _
  dsimp only
  have hidx : k + 1 - (N : ℤ) = k - (N : ℤ) + 1 := by ring
  rw [hidx]
  exact windowVec_add_one_eq_brunovsky s k

/-- Along any chain-of-integrators trajectory, the difference
$e(k) = \xi(k) - s_{[k - N, k - 1]}$ advances by Powers of the nilpotent Brunovsky shift matrix:
$\xi(k_0 + m) - s_{[k_0 + m - N, k_0 + m - 1]} = A_c^m (\xi(k_0) - s_{[k_0 - N, k_0 - 1]})$. -/
theorem IsIntegratorChainTrajectory.sub_windowVec_add_nat {N : ℕ} {ξ : ℤ → (Fin N → ℝ)}
    {s : ℤ → ℝ} {k₀ : ℤ} (hξ : IsIntegratorChainTrajectory N ξ s k₀) (m : ℕ) :
    ξ (k₀ + (m : ℤ)) - windowVec s (k₀ + (m : ℤ) - (N : ℤ)) N =
      (brunovskyA N ^ m) *ᵥ (ξ k₀ - windowVec s (k₀ - (N : ℤ)) N) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hkm : k₀ ≤ k₀ + (m : ℤ) := by omega
    have hidx : k₀ + ((m + 1 : ℕ) : ℤ) = (k₀ + (m : ℤ)) + 1 := by push_cast; ring
    have hwin : k₀ + (m : ℤ) + 1 - (N : ℤ) = k₀ + (m : ℤ) - (N : ℤ) + 1 := by ring
    rw [hidx, hξ (k₀ + (m : ℤ)) hkm, hwin, windowVec_add_one_eq_brunovsky,
      add_sub_add_right_eq_sub, ← mulVec_sub, ih, pow_succ', ← mulVec_mulVec]

/-- If a chain-of-integrators trajectory is initialized at
$\xi(k_0) = s_{[k_0 - N, k_0 - 1]}$, then $\xi(k) = s_{[k - N, k - 1]}$ for all $k \ge k_0$
(Section III.A, line 373). -/
theorem IsIntegratorChainTrajectory.eq_windowVec_of_init {N : ℕ} {ξ : ℤ → (Fin N → ℝ)}
    {s : ℤ → ℝ} {k₀ : ℤ} (hξ : IsIntegratorChainTrajectory N ξ s k₀)
    (hinit : ξ k₀ = windowVec s (k₀ - (N : ℤ)) N) :
    ∀ k ≥ k₀, ξ k = windowVec s (k - (N : ℤ)) N := by
  intro k hk
  have hk_eq : k = k₀ + ((k - k₀).toNat : ℤ) := by omega
  rw [hk_eq]
  have hsub := hξ.sub_windowVec_add_nat (k - k₀).toNat
  rw [hinit, sub_self, mulVec_zero, sub_eq_zero] at hsub
  exact hsub

/-- **Deadbeat window reconstruction** (Section IV, lines 1018–1019): independently of the
initial condition $\xi(k_0) \in \mathbb{R}^N$, any solution of $\xi(k + 1) = A_c \xi(k) + B_c s(k)$
satisfies $\xi(k) = s_{[k - N, k - 1]}$ for all $k \ge k_0 + N$. -/
theorem IsIntegratorChainTrajectory.eq_windowVec_of_ge_add {N : ℕ} {ξ : ℤ → (Fin N → ℝ)}
    {s : ℤ → ℝ} {k₀ : ℤ} (hξ : IsIntegratorChainTrajectory N ξ s k₀) :
    ∀ k ≥ k₀ + (N : ℤ), ξ k = windowVec s (k - (N : ℤ)) N := by
  intro k hk
  have hk_eq : k = k₀ + ((k - k₀).toNat : ℤ) := by omega
  have hm : N ≤ (k - k₀).toNat := by omega
  rw [hk_eq]
  have hsub := hξ.sub_windowVec_add_nat (k - k₀).toNat
  have hzero : (brunovskyA N ^ (k - k₀).toNat) *ᵥ (ξ k₀ - windowVec s (k₀ - (N : ℤ)) N) = 0 := by
    ext i
    rw [brunovskyA_pow_mulVec_apply, Pi.zero_apply]
    have hnot : ¬ (i.1 + (k - k₀).toNat < N) := by omega
    exact dite_eq_right hnot
  rw [hzero] at hsub
  exact sub_eq_zero.mp hsub

/-- **Input-output equivalence of the dynamically extended auxiliary system `(10)`**
(Section III.A, lines 366–374): once $(w(\overline{k}), \xi(\overline{k})) =
(y_{[\overline{k} - N, \overline{k} - 1]}, u_{[\overline{k} - N, \overline{k} - 1]})$, the
extended system $w^+ = \tilde{f}(w, \xi)$, $\xi^+ = A_c \xi + B_c u$, $y_w = \tilde{h}(w, \xi)$
matches the input-output and state behavior of `(1)` for all $k \ge \overline{k}$. -/
theorem extendedAuxSystem_equivalence {n : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {h : (Fin n → ℝ) → ℝ}
    {𝒳 : Set (Fin n → ℝ)} {𝒰 : Set ℝ} {N : ℕ}
    (huo : IsUniformlyObservableOn f h 𝒳 𝒰 N)
    {x : ℤ → (Fin n → ℝ)} {u y : ℤ → ℝ}
    (htraj : IsSystemTrajectory f h x u y)
    {k₀ : ℤ}
    (hx_mem : ∀ k ≥ k₀, x (k - (N : ℤ)) ∈ 𝒳)
    (hu_mem : ∀ k ≥ k₀, ∀ i : Fin N, windowVec u (k - (N : ℤ)) N i ∈ 𝒰)
    {w ξ : ℤ → (Fin N → ℝ)} {y_w : ℤ → ℝ}
    (hw_step : ∀ k ≥ k₀, w (k + 1) = auxTransitionMap f h 𝒳 N (w k) (ξ k))
    (hξ_step : IsIntegratorChainTrajectory N ξ u k₀)
    (hyw_step : ∀ k ≥ k₀, y_w k = auxOutputMap f h 𝒳 N (w k) (ξ k))
    (hw_init : w k₀ = windowVec y (k₀ - (N : ℤ)) N)
    (hξ_init : ξ k₀ = windowVec u (k₀ - (N : ℤ)) N) :
    ∀ k ≥ k₀,
      w k = windowVec y (k - (N : ℤ)) N ∧
        ξ k = windowVec u (k - (N : ℤ)) N ∧
        y_w k = y k ∧
        x k = auxStateMap f h 𝒳 N (w k) (ξ k) := by
  have hξ_eq := hξ_step.eq_windowVec_of_init hξ_init
  have haux := auxSystem_equivalence huo htraj hx_mem hu_mem hw_step hyw_step hξ_eq hw_init
  intro k hk
  obtain ⟨hwk, hywk, hxk⟩ := haux k hk
  exact ⟨hwk, hξ_eq k hk, hywk, hxk⟩

/-! ### 2. Dictionary Parameterization and Extended Closed-Loop System (Section III.B) -/

/-- Domain of definition of the extended auxiliary system `(10)` and `(13)` (Section III.B,
lines 379 and 463): $\xi \in \mathcal{U}^N$ and $w \in \Phi_N(\mathcal{X}, \xi_{[0, N - 2]})$. -/
def InExtendedDomain {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (h : (Fin n → ℝ) → ℝ) (𝒳 : Set (Fin n → ℝ)) (𝒰 : Set ℝ) (N : ℕ)
    (w ξ : Fin N → ℝ) : Prop :=
  (∀ i, ξ i ∈ 𝒰) ∧ ∃ x ∈ 𝒳, observabilityMap f h N x (initVec ξ) = w

/-- Definitional unfolding of `InExtendedDomain`. -/
theorem inExtendedDomain_def {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (h : (Fin n → ℝ) → ℝ) (𝒳 : Set (Fin n → ℝ)) (𝒰 : Set ℝ) (N : ℕ)
    (w ξ : Fin N → ℝ) :
    InExtendedDomain f h 𝒳 𝒰 N w ξ =
      ((∀ i, ξ i ∈ 𝒰) ∧ ∃ x ∈ 𝒳, observabilityMap f h N x (initVec ξ) = w) := rfl

@[simp, grind =]
lemma inExtendedDomain_iff {n : ℕ} {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    {h : (Fin n → ℝ) → ℝ} {𝒳 : Set (Fin n → ℝ)} {𝒰 : Set ℝ} {N : ℕ}
    {w ξ : Fin N → ℝ} :
    InExtendedDomain f h 𝒳 𝒰 N w ξ ↔
      (∀ i, ξ i ∈ 𝒰) ∧ ∃ x ∈ 𝒳, observabilityMap f h N x (initVec ξ) = w := Iff.rfl

/-- Under Assumption 1 and $f(0, 0) = 0$, $h(0) = 0$, the origin $(w, \xi) = (0, 0)$ lies in
`InExtendedDomain` (Section III.C, line 933). -/
theorem IsUniformlyObservableOn.inExtendedDomain_zero {n : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {h : (Fin n → ℝ) → ℝ}
    {𝒳 : Set (Fin n → ℝ)} {𝒰 : Set ℝ} {N : ℕ}
    (huo : IsUniformlyObservableOn f h 𝒳 𝒰 N) (hf0 : f 0 0 = 0) (hh0 : h 0 = 0) :
    InExtendedDomain f h 𝒳 𝒰 N 0 0 :=
  ⟨fun _ ↦ huo.2.2.2.1, 0, huo.2.2.1, by simp [observabilityMap_zero hf0 hh0]⟩

/-- Structured dictionary vector
$Z(w, \xi) = [w^\top, \xi^\top, Q(w, \xi)^\top]^\top \in \mathbb{R}^{2N + m}$ comprising the
linear state $[w; \xi] \in \mathbb{R}^{2N}$ and the nonlinear dictionary block
$Q(w, \xi) \in \mathbb{R}^m$ (where $S = 2N + m$; Section III.B, lines 390–396). -/
def dictionaryVec {N m : ℕ} (Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ))
    (w ξ : Fin N → ℝ) : (Fin N ⊕ Fin N) ⊕ Fin m → ℝ :=
  Sum.elim (Sum.elim w ξ) (Q w ξ)

/-- Definitional unfolding of `dictionaryVec`. -/
theorem dictionaryVec_def {N m : ℕ} (Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ))
    (w ξ : Fin N → ℝ) :
    dictionaryVec Q w ξ = Sum.elim (Sum.elim w ξ) (Q w ξ) := rfl

@[simp, grind =]
lemma dictionaryVec_inl_inl {N m : ℕ} (Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ))
    (w ξ : Fin N → ℝ) (i : Fin N) :
    dictionaryVec Q w ξ (Sum.inl (Sum.inl i)) = w i := rfl

@[simp, grind =]
lemma dictionaryVec_inl_inr {N m : ℕ} (Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ))
    (w ξ : Fin N → ℝ) (i : Fin N) :
    dictionaryVec Q w ξ (Sum.inl (Sum.inr i)) = ξ i := rfl

@[simp, grind =]
lemma dictionaryVec_inr {N m : ℕ} (Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ))
    (w ξ : Fin N → ℝ) (j : Fin m) :
    dictionaryVec Q w ξ (Sum.inr j) = Q w ξ j := rfl

/-- If $Q(0, 0) = 0$, then $Z(0, 0) = 0$. -/
@[simp]
theorem dictionaryVec_zero {N m : ℕ} {Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ)}
    (hQ0 : Q 0 0 = 0) :
    dictionaryVec Q 0 0 = 0 := by
  ext idx
  rcases idx with (i | i) | j <;> simp [hQ0]

/-- **Assumption 2 (`\label{asspt-dictionary}`, lines 378–396)**: $Q$ is continuous (so
$Z(w, \xi) = [w; \xi; Q(w, \xi)]$ is a vector of continuous functions) and for every
$\xi \in \mathcal{U}^N$ and $w \in \Phi_N(\mathcal{X}, \xi_{[0, N - 2]})$,
$\tilde{h}(w, \xi) = \alpha Z(w, \xi)$. -/
def IsDictionarySpanOn {n N m : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (h : (Fin n → ℝ) → ℝ) (𝒳 : Set (Fin n → ℝ)) (𝒰 : Set ℝ)
    (Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ))
    (α : (Fin N ⊕ Fin N) ⊕ Fin m → ℝ) : Prop :=
  Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ Q p.1 p.2) ∧
    ∀ w ξ : Fin N → ℝ, InExtendedDomain f h 𝒳 𝒰 N w ξ →
      auxOutputMap f h 𝒳 N w ξ = α ⬝ᵥ dictionaryVec Q w ξ

/-- Definitional unfolding of `IsDictionarySpanOn`. -/
theorem isDictionarySpanOn_def {n N m : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (h : (Fin n → ℝ) → ℝ) (𝒳 : Set (Fin n → ℝ)) (𝒰 : Set ℝ)
    (Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ))
    (α : (Fin N ⊕ Fin N) ⊕ Fin m → ℝ) :
    IsDictionarySpanOn f h 𝒳 𝒰 Q α =
      (Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ Q p.1 p.2) ∧
        ∀ w ξ : Fin N → ℝ, InExtendedDomain f h 𝒳 𝒰 N w ξ →
          auxOutputMap f h 𝒳 N w ξ = α ⬝ᵥ dictionaryVec Q w ξ) := rfl

@[simp, grind =]
lemma isDictionarySpanOn_iff {n N m : ℕ} {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    {h : (Fin n → ℝ) → ℝ} {𝒳 : Set (Fin n → ℝ)} {𝒰 : Set ℝ}
    {Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ)}
    {α : (Fin N ⊕ Fin N) ⊕ Fin m → ℝ} :
    IsDictionarySpanOn f h 𝒳 𝒰 Q α ↔
      Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ Q p.1 p.2) ∧
        ∀ w ξ : Fin N → ℝ, InExtendedDomain f h 𝒳 𝒰 N w ξ →
          auxOutputMap f h 𝒳 N w ξ = α ⬝ᵥ dictionaryVec Q w ξ := Iff.rfl

/-- Block-diagonal state matrix $A = \mathrm{diag}(A_c, A_c) \in \mathbb{R}^{2N \times 2N}$ in
equation `(11)` (lines 419–423). -/
def extendedA (N : ℕ) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  fromBlocks (brunovskyA N) 0 0 (brunovskyA N)

/-- Definitional unfolding of `extendedA`. -/
theorem extendedA_def (N : ℕ) :
    extendedA N = fromBlocks (brunovskyA N) 0 0 (brunovskyA N) := rfl

@[simp]
theorem extendedA_mulVec (N : ℕ) (w ξ : Fin N → ℝ) :
    extendedA N *ᵥ Sum.elim w ξ = Sum.elim (brunovskyA N *ᵥ w) (brunovskyA N *ᵥ ξ) := by
  rw [extendedA, fromBlocks_mulVec]
  simp

/-- Input vector $B_1 = [0; B_c] \in \mathbb{R}^{2N}$ in equation `(11)` (lines 424–428). -/
def extendedB1 (N : ℕ) : Fin N ⊕ Fin N → ℝ :=
  Sum.elim (0 : Fin N → ℝ) (brunovskyB N)

/-- Definitional unfolding of `extendedB1`. -/
theorem extendedB1_def (N : ℕ) : extendedB1 N = Sum.elim (0 : Fin N → ℝ) (brunovskyB N) := rfl

@[simp]
lemma extendedB1_inl (N : ℕ) (i : Fin N) : extendedB1 N (Sum.inl i) = 0 := rfl

@[simp]
lemma extendedB1_inr (N : ℕ) (i : Fin N) : extendedB1 N (Sum.inr i) = brunovskyB N i := rfl

/-- Nonlinearity injection vector $B_2 = [B_c; 0] \in \mathbb{R}^{2N}$ in equation `(11)`
(lines 429–433). -/
def extendedB2 (N : ℕ) : Fin N ⊕ Fin N → ℝ :=
  Sum.elim (brunovskyB N) (0 : Fin N → ℝ)

/-- Definitional unfolding of `extendedB2`. -/
theorem extendedB2_def (N : ℕ) : extendedB2 N = Sum.elim (brunovskyB N) (0 : Fin N → ℝ) := rfl

@[simp]
lemma extendedB2_inl (N : ℕ) (i : Fin N) : extendedB2 N (Sum.inl i) = brunovskyB N i := rfl

@[simp]
lemma extendedB2_inr (N : ℕ) (i : Fin N) : extendedB2 N (Sum.inr i) = 0 := rfl

/-- Dictionary feedback control law $u = \kappa Z(w, \xi)$ in equations `(12)` and `(18)`. -/
def feedbackControl {N m : ℕ} (Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ))
    (κ : (Fin N ⊕ Fin N) ⊕ Fin m → ℝ) (w ξ : Fin N → ℝ) : ℝ :=
  κ ⬝ᵥ dictionaryVec Q w ξ

/-- Definitional unfolding of `feedbackControl`. -/
theorem feedbackControl_def {N m : ℕ} (Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ))
    (κ : (Fin N ⊕ Fin N) ⊕ Fin m → ℝ) (w ξ : Fin N → ℝ) :
    feedbackControl Q κ w ξ = κ ⬝ᵥ dictionaryVec Q w ξ := rfl

/-- Actual extended closed-loop state transition map `(19)`:
$w^+ = \tilde{f}(w, \xi)$, $\xi^+ = A_c \xi + B_c \kappa Z(w, \xi)$. -/
noncomputable def actualExtendedClosedLoopStep {n N m : ℕ}
    (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (h : (Fin n → ℝ) → ℝ) (𝒳 : Set (Fin n → ℝ))
    (Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ))
    (κ : (Fin N ⊕ Fin N) ⊕ Fin m → ℝ)
    (z : Fin N ⊕ Fin N → ℝ) : Fin N ⊕ Fin N → ℝ :=
  let w := z ∘ Sum.inl
  let ξ := z ∘ Sum.inr
  Sum.elim (auxTransitionMap f h 𝒳 N w ξ)
    (brunovskyA N *ᵥ ξ + feedbackControl Q κ w ξ • brunovskyB N)

/-- Definitional unfolding of `actualExtendedClosedLoopStep`. -/
theorem actualExtendedClosedLoopStep_def {n N m : ℕ}
    (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (h : (Fin n → ℝ) → ℝ) (𝒳 : Set (Fin n → ℝ))
    (Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ))
    (κ : (Fin N ⊕ Fin N) ⊕ Fin m → ℝ)
    (z : Fin N ⊕ Fin N → ℝ) :
    actualExtendedClosedLoopStep f h 𝒳 Q κ z =
      Sum.elim (auxTransitionMap f h 𝒳 N (z ∘ Sum.inl) (z ∘ Sum.inr))
        (brunovskyA N *ᵥ (z ∘ Sum.inr) +
          feedbackControl Q κ (z ∘ Sum.inl) (z ∘ Sum.inr) • brunovskyB N) := rfl

/-- Dictionary extended closed-loop state transition map `(13)`:
$[w^+; \xi^+] = A [w; \xi] + B_1 \kappa Z(w, \xi) + B_2 \alpha Z(w, \xi)$. -/
def dictExtendedClosedLoopStep {N m : ℕ}
    (Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ))
    (α κ : (Fin N ⊕ Fin N) ⊕ Fin m → ℝ)
    (z : Fin N ⊕ Fin N → ℝ) : Fin N ⊕ Fin N → ℝ :=
  let w := z ∘ Sum.inl
  let ξ := z ∘ Sum.inr
  extendedA N *ᵥ z + feedbackControl Q κ w ξ • extendedB1 N +
    (α ⬝ᵥ dictionaryVec Q w ξ) • extendedB2 N

/-- On the domain of definition `InExtendedDomain`, Assumption 2 (`IsDictionarySpanOn`) implies
that the actual extended closed-loop step `(19)` coincides with the dictionary closed-loop step
`(13)` (Section III.B, lines 398–463). -/
theorem actualExtendedClosedLoopStep_eq_dictExtendedClosedLoopStep {n N m : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {h : (Fin n → ℝ) → ℝ}
    {𝒳 : Set (Fin n → ℝ)} {𝒰 : Set ℝ}
    {Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ)}
    {α κ : (Fin N ⊕ Fin N) ⊕ Fin m → ℝ}
    (hdict : IsDictionarySpanOn f h 𝒳 𝒰 Q α)
    {z : Fin N ⊕ Fin N → ℝ}
    (hdom : InExtendedDomain f h 𝒳 𝒰 N (z ∘ Sum.inl) (z ∘ Sum.inr)) :
    actualExtendedClosedLoopStep f h 𝒳 Q κ z = dictExtendedClosedLoopStep Q α κ z := by
  have hhz := hdict.2 (z ∘ Sum.inl) (z ∘ Sum.inr) hdom
  have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by
    ext idx; rcases idx with i | i <;> rfl
  have hAz : extendedA N *ᵥ z =
      Sum.elim (brunovskyA N *ᵥ (z ∘ Sum.inl)) (brunovskyA N *ᵥ (z ∘ Sum.inr)) := by
    nth_rw 1 [hz]
    exact extendedA_mulVec N (z ∘ Sum.inl) (z ∘ Sum.inr)
  ext idx
  rcases idx with i | i
  · simp [actualExtendedClosedLoopStep, dictExtendedClosedLoopStep, auxTransitionMap_def,
      hAz, hhz]
  · simp [actualExtendedClosedLoopStep, dictExtendedClosedLoopStep, hAz]

/-! ### 3. Dataset Matrices, Multiple Experiments, and Lemma 2 (Section III.C) -/

/-- **Assumption 3 (`\label{asspt:dataset-in-the-right-domain}`, lines 483–486)**:
for every sample index $i \in \{0, \dots, T - 1\}$, $U(i) \in \mathcal{U}^N$ and
$Y(i) \in \Phi_N(\mathcal{X}, u_{[i, i + N - 2]})$. -/
def IsDatasetInDomain {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (h : (Fin n → ℝ) → ℝ) (𝒳 : Set (Fin n → ℝ)) (𝒰 : Set ℝ) (N T : ℕ)
    (u y : ℤ → ℝ) : Prop :=
  ∀ i : Fin T, InExtendedDomain f h 𝒳 𝒰 N (windowVec y i.1 N) (windowVec u i.1 N)

/-- Definitional unfolding of `IsDatasetInDomain`. -/
theorem isDatasetInDomain_def {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (h : (Fin n → ℝ) → ℝ) (𝒳 : Set (Fin n → ℝ)) (𝒰 : Set ℝ) (N T : ℕ)
    (u y : ℤ → ℝ) :
    IsDatasetInDomain f h 𝒳 𝒰 N T u y =
      (∀ i : Fin T, InExtendedDomain f h 𝒳 𝒰 N (windowVec y i.1 N) (windowVec u i.1 N)) := rfl

@[simp, grind =]
lemma isDatasetInDomain_iff {n : ℕ} {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    {h : (Fin n → ℝ) → ℝ} {𝒳 : Set (Fin n → ℝ)} {𝒰 : Set ℝ} {N T : ℕ}
    {u y : ℤ → ℝ} :
    IsDatasetInDomain f h 𝒳 𝒰 N T u y ↔
      ∀ i : Fin T, InExtendedDomain f h 𝒳 𝒰 N (windowVec y i.1 N) (windowVec u i.1 N) := Iff.rfl

/-- Multi-experiment data matrix $Y_0 = [Y_0^0 \;\cdots\; Y_0^{T - 1}] \in \mathbb{R}^{N \times T}$
from $T$ experiments $(u^j, y^j)$ (Remark 1, line 605). -/
def multiExpY0 (N T : ℕ) (y : Fin T → ℤ → ℝ) : Matrix (Fin N) (Fin T) ℝ :=
  of fun r j ↦ windowVec (y j) 0 N r

/-- Multi-experiment data matrix $V_0 = [U_0^0 \;\cdots\; U_0^{T - 1}] \in \mathbb{R}^{N \times T}$
from $T$ experiments $(u^j, y^j)$ (Remark 1, line 610). -/
def multiExpV0 (N T : ℕ) (u : Fin T → ℤ → ℝ) : Matrix (Fin N) (Fin T) ℝ :=
  of fun r j ↦ windowVec (u j) 0 N r

/-- Multi-experiment data matrix $Y_1 = [Y_1^0 \;\cdots\; Y_1^{T - 1}] \in \mathbb{R}^{N \times T}$
from $T$ experiments $(u^j, y^j)$ (Remark 1, line 615). -/
def multiExpY1 (N T : ℕ) (y : Fin T → ℤ → ℝ) : Matrix (Fin N) (Fin T) ℝ :=
  of fun r j ↦ windowVec (y j) 1 N r

/-- Multi-experiment data matrix $V_1 = [U_1^0 \;\cdots\; U_1^{T - 1}] \in \mathbb{R}^{N \times T}$
from $T$ experiments $(u^j, y^j)$ (Remark 1, line 620). -/
def multiExpV1 (N T : ℕ) (u : Fin T → ℤ → ℝ) : Matrix (Fin N) (Fin T) ℝ :=
  of fun r j ↦ windowVec (u j) 1 N r

/-- Multi-experiment data matrix $Q_0 = [Q_0^0 \;\cdots\; Q_0^{T - 1}] \in \mathbb{R}^{m \times T}$
from $T$ experiments $(u^j, y^j)$ (Remark 1, line 625). -/
def multiExpQ0 {N m : ℕ} (T : ℕ) (Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ))
    (u y : Fin T → ℤ → ℝ) : Matrix (Fin m) (Fin T) ℝ :=
  of fun r j ↦ Q (windowVec (y j) 0 N) (windowVec (u j) 0 N) r

/-- Multi-experiment input vector $U_0 = [u^0(N) \;\cdots\; u^{T - 1}(N)]^\top \in \mathbb{R}^T$
from $T$ experiments $(u^j, y^j)$ (Remark 1, line 631). -/
def multiExpU0 (N T : ℕ) (u : Fin T → ℤ → ℝ) : Fin T → ℝ :=
  fun j ↦ u j (N : ℤ)

/-- Single-experiment data matrix $Y_0 = [Y(0) \;\cdots\; Y(T - 1)] \in \mathbb{R}^{N \times T}$
defined in equation `(14)`. -/
def datasetY0 (N T : ℕ) (y : ℤ → ℝ) : Matrix (Fin N) (Fin T) ℝ :=
  multiExpY0 N T (fun j k ↦ y ((j.1 : ℤ) + k))

@[simp, grind =]
lemma datasetY0_apply (N T : ℕ) (y : ℤ → ℝ) (r : Fin N) (j : Fin T) :
    datasetY0 N T y r j = y ((j.1 : ℤ) + (r.1 : ℤ)) := by
  simp [datasetY0, multiExpY0]

/-- Single-experiment data matrix $V_0 = [U(0) \;\cdots\; U(T - 1)] \in \mathbb{R}^{N \times T}$
defined in equation `(14)`. -/
def datasetV0 (N T : ℕ) (u : ℤ → ℝ) : Matrix (Fin N) (Fin T) ℝ :=
  multiExpV0 N T (fun j k ↦ u ((j.1 : ℤ) + k))

@[simp, grind =]
lemma datasetV0_apply (N T : ℕ) (u : ℤ → ℝ) (r : Fin N) (j : Fin T) :
    datasetV0 N T u r j = u ((j.1 : ℤ) + (r.1 : ℤ)) := by
  simp [datasetV0, multiExpV0]

/-- Single-experiment data matrix $Y_1 = [Y(1) \;\cdots\; Y(T)] \in \mathbb{R}^{N \times T}$
defined in equation `(14)`. -/
def datasetY1 (N T : ℕ) (y : ℤ → ℝ) : Matrix (Fin N) (Fin T) ℝ :=
  multiExpY1 N T (fun j k ↦ y ((j.1 : ℤ) + k))

@[simp, grind =]
lemma datasetY1_apply (N T : ℕ) (y : ℤ → ℝ) (r : Fin N) (j : Fin T) :
    datasetY1 N T y r j = y ((j.1 : ℤ) + (1 + (r.1 : ℤ))) := by
  simp [datasetY1, multiExpY1]

/-- Single-experiment data matrix $V_1 = [U(1) \;\cdots\; U(T)] \in \mathbb{R}^{N \times T}$
defined in equation `(14)`. -/
def datasetV1 (N T : ℕ) (u : ℤ → ℝ) : Matrix (Fin N) (Fin T) ℝ :=
  multiExpV1 N T (fun j k ↦ u ((j.1 : ℤ) + k))

@[simp, grind =]
lemma datasetV1_apply (N T : ℕ) (u : ℤ → ℝ) (r : Fin N) (j : Fin T) :
    datasetV1 N T u r j = u ((j.1 : ℤ) + (1 + (r.1 : ℤ))) := by
  simp [datasetV1, multiExpV1]

/-- Single-experiment data matrix $Q_0 = [Q(0) \;\cdots\; Q(T - 1)] \in \mathbb{R}^{m \times T}$
defined in equation `(14)`. -/
def datasetQ0 {N m : ℕ} (T : ℕ) (Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ))
    (u y : ℤ → ℝ) : Matrix (Fin m) (Fin T) ℝ :=
  multiExpQ0 T Q (fun j k ↦ u ((j.1 : ℤ) + k)) (fun j k ↦ y ((j.1 : ℤ) + k))

@[simp, grind =]
lemma datasetQ0_apply {N m : ℕ} (T : ℕ) (Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ))
    (u y : ℤ → ℝ) (r : Fin m) (j : Fin T) :
    datasetQ0 T Q u y r j =
      Q (windowVec (fun k ↦ y ((j.1 : ℤ) + k)) 0 N)
        (windowVec (fun k ↦ u ((j.1 : ℤ) + k)) 0 N) r := rfl

/-- Single-experiment input vector $U_0 = [u(N) \;\cdots\; u(N + T - 1)]^\top \in \mathbb{R}^T$
defined in equation `(14)`. -/
def datasetU0 (N T : ℕ) (u : ℤ → ℝ) : Fin T → ℝ :=
  multiExpU0 N T (fun j k ↦ u ((j.1 : ℤ) + k))

/-- Vertical block stack $\begin{bmatrix} Y \\ V \end{bmatrix} \in \mathbb{R}^{2N \times T}$ of two
$N \times T$ data matrices (used for $\mathcal{X}_0 = [Y_0; V_0]$ and
$\mathcal{X}_1 = [Y_1; V_1]$ in equation `(17)`). -/
def stackXY {N T : ℕ} (Y V : Matrix (Fin N) (Fin T) ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin T) ℝ :=
  of (Sum.elim Y V)

@[simp, grind =]
lemma stackXY_inl {N T : ℕ} (Y V : Matrix (Fin N) (Fin T) ℝ) (i : Fin N) (j : Fin T) :
    stackXY Y V (Sum.inl i) j = Y i j := rfl

@[simp, grind =]
lemma stackXY_inr {N T : ℕ} (Y V : Matrix (Fin N) (Fin T) ℝ) (i : Fin N) (j : Fin T) :
    stackXY Y V (Sum.inr i) j = V i j := rfl

/-- Full dictionary data matrix
$\begin{bmatrix} Y_0 \\ V_0 \\ Q_0 \end{bmatrix} \in \mathbb{R}^{(2N + m) \times T}$ appearing in
equations `(15)`, `(16)`, `(18b)`, and `(18d)`. -/
def stackZ0 {N m T : ℕ} (Y₀ V₀ : Matrix (Fin N) (Fin T) ℝ) (Q₀ : Matrix (Fin m) (Fin T) ℝ) :
    Matrix ((Fin N ⊕ Fin N) ⊕ Fin m) (Fin T) ℝ :=
  of (Sum.elim (stackXY Y₀ V₀) Q₀)

@[simp, grind =]
lemma stackZ0_inl {N m T : ℕ} (Y₀ V₀ : Matrix (Fin N) (Fin T) ℝ)
    (Q₀ : Matrix (Fin m) (Fin T) ℝ) (i : Fin N ⊕ Fin N) (j : Fin T) :
    stackZ0 Y₀ V₀ Q₀ (Sum.inl i) j = stackXY Y₀ V₀ i j := rfl

@[simp, grind =]
lemma stackZ0_inr {N m T : ℕ} (Y₀ V₀ : Matrix (Fin N) (Fin T) ℝ)
    (Q₀ : Matrix (Fin m) (Fin T) ℝ) (r : Fin m) (j : Fin T) :
    stackZ0 Y₀ V₀ Q₀ (Sum.inr r) j = Q₀ r j := rfl

/-- Column `j` of `stackZ0 Y₀ V₀ Q₀` is the dictionary vector evaluated at column `j` of `Y₀` and
`V₀` whenever column `j` of `Q₀` is `Q (Y₀ · j) (V₀ · j)`. -/
theorem stackZ0_col_eq_dictionaryVec {N m T : ℕ} (Y₀ V₀ : Matrix (Fin N) (Fin T) ℝ)
    (Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ)) (j : Fin T) :
    (fun idx ↦ stackZ0 Y₀ V₀ (of fun r t ↦ Q (fun i ↦ Y₀ i t) (fun i ↦ V₀ i t) r) idx j) =
      dictionaryVec Q (fun i ↦ Y₀ i j) (fun i ↦ V₀ i j) := by
  ext idx
  rcases idx with (i | i) | r <;> rfl

/-- **Multi-experiment dataset matrix identity** (`\label{dataset-matrices-identity}` and
Remark 1 `\label{rem.mult-experiments}`, lines 528–639): across $T$ independent experiments
$(x^j, u^j, y^j)$ satisfying system `(1)` with $x^j(0) \in \mathcal{X}$ and
$U_0^j \in \mathcal{U}^N$, the stacked data matrices satisfy
$\begin{bmatrix} Y_1 \\ V_1 \end{bmatrix} = A \begin{bmatrix} Y_0 \\ V_0 \end{bmatrix}
+ B_1 U_0 + B_2 \alpha \begin{bmatrix} Y_0 \\ V_0 \\ Q_0 \end{bmatrix}$. -/
theorem multiExperiment_datasetMatrices_identity {n N m T : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {h : (Fin n → ℝ) → ℝ}
    {𝒳 : Set (Fin n → ℝ)} {𝒰 : Set ℝ}
    (huo : IsUniformlyObservableOn f h 𝒳 𝒰 N)
    {Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ)}
    {α : (Fin N ⊕ Fin N) ⊕ Fin m → ℝ}
    (hdict : IsDictionarySpanOn f h 𝒳 𝒰 Q α)
    {x : Fin T → ℤ → (Fin n → ℝ)} {u y : Fin T → ℤ → ℝ}
    (htraj : ∀ j : Fin T, IsSystemTrajectory f h (x j) (u j) (y j))
    (hx0 : ∀ j : Fin T, x j 0 ∈ 𝒳)
    (hu0 : ∀ j : Fin T, ∀ i : Fin N, windowVec (u j) 0 N i ∈ 𝒰) :
    stackXY (multiExpY1 N T y) (multiExpV1 N T u) =
      extendedA N * stackXY (multiExpY0 N T y) (multiExpV0 N T u) +
        vecMulVec (extendedB1 N) (multiExpU0 N T u) +
        vecMulVec (extendedB2 N)
          ((stackZ0 (multiExpY0 N T y) (multiExpV0 N T u) (multiExpQ0 T Q u y))ᵀ *ᵥ α) := by
  ext idx j
  have hobs : windowVec (y j) 0 N =
      observabilityMap f h N (x j 0) (initVec (windowVec (u j) 0 N)) := by
    have h0 := (htraj j).windowVec_output_eq_observabilityMap (N : ℤ) N
    rw [sub_self] at h0
    rwa [initVec_windowVec]
  have hdom : InExtendedDomain f h 𝒳 𝒰 N (windowVec (y j) 0 N) (windowVec (u j) 0 N) :=
    ⟨hu0 j, x j 0, hx0 j, hobs.symm⟩
  have hinv : observabilityLeftInv f h 𝒳 N (windowVec (y j) 0 N)
      (initVec (windowVec (u j) 0 N)) = x j 0 := by
    rw [hobs]
    exact huo.observabilityLeftInv_eq (hx0 j) fun i ↦ hu0 j ⟨i.1, by omega⟩
  have hyN : y j (N : ℤ) = auxOutputMap f h 𝒳 N (windowVec (y j) 0 N) (windowVec (u j) 0 N) := by
    have hout := (htraj j).output_eq_comp_iteratedTransition (N : ℤ) N
    rw [sub_self] at hout
    rw [hout, auxOutputMap_def, auxStateMap_def, hinv]
  have hyN_dict : y j (N : ℤ) =
      ((stackZ0 (multiExpY0 N T y) (multiExpV0 N T u) (multiExpQ0 T Q u y))ᵀ *ᵥ α) j := by
    rw [hyN, hdict.2 _ _ hdom, mulVec, dotProduct_comm]
    congr 1
    ext r
    rcases r with (i | i) | r <;> rfl
  rcases idx with i | i
  · have hy_shift := congrFun (windowVec_add_one_eq_brunovsky (N := N) (y j) (N : ℤ)) i
    rw [sub_self, zero_add] at hy_shift
    have hA : (extendedA N * stackXY (multiExpY0 N T y) (multiExpV0 N T u)) (Sum.inl i) j =
        (brunovskyA N *ᵥ windowVec (y j) 0 N) i := by
      simp [extendedA, Matrix.mul_apply, Fintype.sum_sum_type, mulVec, dotProduct, multiExpY0]
    simp only [stackXY_inl, Matrix.add_apply, vecMulVec_apply, extendedB1_inl, extendedB2_inl,
      zero_mul, add_zero, hA, ← hyN_dict]
    simpa [multiExpY1, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hy_shift
  · have hu_shift := congrFun (windowVec_add_one_eq_brunovsky (N := N) (u j) (N : ℤ)) i
    rw [sub_self, zero_add] at hu_shift
    have hA : (extendedA N * stackXY (multiExpY0 N T y) (multiExpV0 N T u)) (Sum.inr i) j =
        (brunovskyA N *ᵥ windowVec (u j) 0 N) i := by
      simp [extendedA, Matrix.mul_apply, Fintype.sum_sum_type, mulVec, dotProduct, multiExpV0]
    simp only [stackXY_inr, Matrix.add_apply, vecMulVec_apply, extendedB1_inr, extendedB2_inr,
      zero_mul, add_zero, hA]
    simpa [multiExpV1, multiExpU0, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hu_shift

/-- **Single-experiment dataset matrix identity `(15)`** (`\label{dataset-matrices-identity}`,
lines 527–545): along any trajectory $(x, u, y)$ of system `(1)` with $x(j) \in \mathcal{X}$ and
$U(j) \in \mathcal{U}^N$ for $j = 0, \dots, T - 1$, the dataset matrices `(14)` satisfy
$\begin{bmatrix} Y_1 \\ V_1 \end{bmatrix} = A \begin{bmatrix} Y_0 \\ V_0 \end{bmatrix}
+ B_1 U_0 + B_2 \alpha \begin{bmatrix} Y_0 \\ V_0 \\ Q_0 \end{bmatrix}$. -/
theorem datasetMatrices_identity {n N m T : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {h : (Fin n → ℝ) → ℝ}
    {𝒳 : Set (Fin n → ℝ)} {𝒰 : Set ℝ}
    (huo : IsUniformlyObservableOn f h 𝒳 𝒰 N)
    {Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ)}
    {α : (Fin N ⊕ Fin N) ⊕ Fin m → ℝ}
    (hdict : IsDictionarySpanOn f h 𝒳 𝒰 Q α)
    {x : ℤ → (Fin n → ℝ)} {u y : ℤ → ℝ}
    (htraj : IsSystemTrajectory f h x u y)
    (hx_mem : ∀ j : Fin T, x (j.1 : ℤ) ∈ 𝒳)
    (hu_mem : ∀ j : Fin T, ∀ i : Fin N, windowVec u (j.1 : ℤ) N i ∈ 𝒰) :
    stackXY (datasetY1 N T y) (datasetV1 N T u) =
      extendedA N * stackXY (datasetY0 N T y) (datasetV0 N T u) +
        vecMulVec (extendedB1 N) (datasetU0 N T u) +
        vecMulVec (extendedB2 N)
          ((stackZ0 (datasetY0 N T y) (datasetV0 N T u) (datasetQ0 T Q u y))ᵀ *ᵥ α) := by
  refine multiExperiment_datasetMatrices_identity huo hdict
    (x := fun j k ↦ x ((j.1 : ℤ) + k))
    (u := fun j k ↦ u ((j.1 : ℤ) + k))
    (y := fun j k ↦ y ((j.1 : ℤ) + k))
    (fun j k ↦ ?_)
    (fun j ↦ by simpa using hx_mem j)
    (fun j i ↦ by simpa [windowVec_apply] using hu_mem j i)
  dsimp only
  have hstep := htraj ((j.1 : ℤ) + k)
  rwa [← add_assoc]

/-- Horizontal block partition $G = \begin{bmatrix} G_1 & G_2 \end{bmatrix} \in
\mathbb{R}^{T \times (2N + m)}$ of $G_1 \in \mathbb{R}^{T \times 2N}$ and
$G_2 \in \mathbb{R}^{T \times m}$ (Lemma 2, lines 660–667). -/
def partitionMatrixG {N m T : ℕ}
    (G₁ : Matrix (Fin T) (Fin N ⊕ Fin N) ℝ) (G₂ : Matrix (Fin T) (Fin m) ℝ) :
    Matrix (Fin T) ((Fin N ⊕ Fin N) ⊕ Fin m) ℝ :=
  of fun t ↦ Sum.elim (G₁ t) (G₂ t)

@[simp, grind =]
lemma partitionMatrixG_inl {N m T : ℕ}
    (G₁ : Matrix (Fin T) (Fin N ⊕ Fin N) ℝ) (G₂ : Matrix (Fin T) (Fin m) ℝ)
    (t : Fin T) (i : Fin N ⊕ Fin N) :
    partitionMatrixG G₁ G₂ t (Sum.inl i) = G₁ t i := rfl

@[simp, grind =]
lemma partitionMatrixG_inr {N m T : ℕ}
    (G₁ : Matrix (Fin T) (Fin N ⊕ Fin N) ℝ) (G₂ : Matrix (Fin T) (Fin m) ℝ)
    (t : Fin T) (j : Fin m) :
    partitionMatrixG G₁ G₂ t (Sum.inr j) = G₂ t j := rfl

/-- Multiplying `partitionMatrixG G₁ G₂` by a dictionary vector `Sum.elim z q` splits into
$G_1 z + G_2 q$. -/
theorem partitionMatrixG_mulVec_sumElim {N m T : ℕ}
    (G₁ : Matrix (Fin T) (Fin N ⊕ Fin N) ℝ) (G₂ : Matrix (Fin T) (Fin m) ℝ)
    (z : Fin N ⊕ Fin N → ℝ) (q : Fin m → ℝ) :
    partitionMatrixG G₁ G₂ *ᵥ Sum.elim z q = G₁ *ᵥ z + G₂ *ᵥ q := by
  ext t
  simp [partitionMatrixG, mulVec, dotProduct, Fintype.sum_sum_type]

/-- The rich-data relation `(16)` (`\label{rich-data}`, lines 644–659):
$\kappa = U_0 G$ (in column-vector form $\kappa = G^\top U_0$) and
$\begin{bmatrix} Y_0 \\ V_0 \\ Q_0 \end{bmatrix} G = I_S$. -/
def IsRichDataFactorization {N m T : ℕ}
    (Y₀ V₀ : Matrix (Fin N) (Fin T) ℝ) (Q₀ : Matrix (Fin m) (Fin T) ℝ) (U₀ : Fin T → ℝ)
    (κ : (Fin N ⊕ Fin N) ⊕ Fin m → ℝ)
    (G : Matrix (Fin T) ((Fin N ⊕ Fin N) ⊕ Fin m) ℝ) : Prop :=
  κ = Gᵀ *ᵥ U₀ ∧ stackZ0 Y₀ V₀ Q₀ * G = 1

/-- Definitional unfolding of `IsRichDataFactorization`. -/
theorem isRichDataFactorization_def {N m T : ℕ}
    (Y₀ V₀ : Matrix (Fin N) (Fin T) ℝ) (Q₀ : Matrix (Fin m) (Fin T) ℝ) (U₀ : Fin T → ℝ)
    (κ : (Fin N ⊕ Fin N) ⊕ Fin m → ℝ)
    (G : Matrix (Fin T) ((Fin N ⊕ Fin N) ⊕ Fin m) ℝ) :
    IsRichDataFactorization Y₀ V₀ Q₀ U₀ κ G =
      (κ = Gᵀ *ᵥ U₀ ∧ stackZ0 Y₀ V₀ Q₀ * G = 1) := rfl

@[simp, grind =]
lemma isRichDataFactorization_iff {N m T : ℕ}
    {Y₀ V₀ : Matrix (Fin N) (Fin T) ℝ} {Q₀ : Matrix (Fin m) (Fin T) ℝ} {U₀ : Fin T → ℝ}
    {κ : (Fin N ⊕ Fin N) ⊕ Fin m → ℝ}
    {G : Matrix (Fin T) ((Fin N ⊕ Fin N) ⊕ Fin m) ℝ} :
    IsRichDataFactorization Y₀ V₀ Q₀ U₀ κ G ↔
      κ = Gᵀ *ᵥ U₀ ∧ stackZ0 Y₀ V₀ Q₀ * G = 1 := Iff.rfl

/-- Under `IsRichDataFactorization` with $G = [G_1 \;\; G_2]$, the upper $2N \times (2N + m)$
block satisfies $[Y_0; V_0] G_1 = I_{2N}$ and $[Y_0; V_0] G_2 = 0$ (lines 801–817). -/
theorem IsRichDataFactorization.stackXY_mul_blocks {N m T : ℕ}
    {Y₀ V₀ : Matrix (Fin N) (Fin T) ℝ} {Q₀ : Matrix (Fin m) (Fin T) ℝ} {U₀ : Fin T → ℝ}
    {κ : (Fin N ⊕ Fin N) ⊕ Fin m → ℝ}
    {G₁ : Matrix (Fin T) (Fin N ⊕ Fin N) ℝ} {G₂ : Matrix (Fin T) (Fin m) ℝ}
    (hrich : IsRichDataFactorization Y₀ V₀ Q₀ U₀ κ (partitionMatrixG G₁ G₂)) :
    stackXY Y₀ V₀ * G₁ = 1 ∧ stackXY Y₀ V₀ * G₂ = 0 := by
  constructor
  · ext i j
    have h1 := congr_arg
      (fun M : Matrix ((Fin N ⊕ Fin N) ⊕ Fin m) ((Fin N ⊕ Fin N) ⊕ Fin m) ℝ ↦
        M (Sum.inl i) (Sum.inl j)) hrich.2
    simpa [Matrix.mul_apply, Matrix.one_apply] using h1
  · ext i j
    have h2 := congr_arg
      (fun M : Matrix ((Fin N ⊕ Fin N) ⊕ Fin m) ((Fin N ⊕ Fin N) ⊕ Fin m) ℝ ↦
        M (Sum.inl i) (Sum.inr j)) hrich.2
    simpa [Matrix.mul_apply, Matrix.one_apply] using h2

/-- Data-driven linear closed-loop matrix $M = \mathcal{X}_1 G_1 \in \mathbb{R}^{2N \times 2N}$
defined in equation `(17)`. -/
def closedLoopMatrixM {N T : ℕ} (Y₁ V₁ : Matrix (Fin N) (Fin T) ℝ)
    (G₁ : Matrix (Fin T) (Fin N ⊕ Fin N) ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  stackXY Y₁ V₁ * G₁

/-- Definitional unfolding of `closedLoopMatrixM`. -/
theorem closedLoopMatrixM_def {N T : ℕ} (Y₁ V₁ : Matrix (Fin N) (Fin T) ℝ)
    (G₁ : Matrix (Fin T) (Fin N ⊕ Fin N) ℝ) :
    closedLoopMatrixM Y₁ V₁ G₁ = stackXY Y₁ V₁ * G₁ := rfl

/-- Data-driven residual nonlinearity matrix $N = \mathcal{X}_1 G_2 \in \mathbb{R}^{2N \times m}$
defined in equation `(17)`. -/
def closedLoopMatrixN {N m T : ℕ} (Y₁ V₁ : Matrix (Fin N) (Fin T) ℝ)
    (G₂ : Matrix (Fin T) (Fin m) ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin m) ℝ :=
  stackXY Y₁ V₁ * G₂

/-- Definitional unfolding of `closedLoopMatrixN`. -/
theorem closedLoopMatrixN_def {N m T : ℕ} (Y₁ V₁ : Matrix (Fin N) (Fin T) ℝ)
    (G₂ : Matrix (Fin T) (Fin m) ℝ) :
    closedLoopMatrixN Y₁ V₁ G₂ = stackXY Y₁ V₁ * G₂ := rfl

/-- Explicit block cancellation identities in the proof of Lemma 2 (lines 819–841):
$A + (\mathcal{X}_1 - A [Y_0; V_0]) G_1 = \mathcal{X}_1 G_1$ and
$(\mathcal{X}_1 - A [Y_0; V_0]) G_2 = \mathcal{X}_1 G_2$. -/
theorem IsRichDataFactorization.proof_block_identities {N m T : ℕ}
    {Y₀ V₀ : Matrix (Fin N) (Fin T) ℝ} {Q₀ : Matrix (Fin m) (Fin T) ℝ} {U₀ : Fin T → ℝ}
    (Y₁ V₁ : Matrix (Fin N) (Fin T) ℝ)
    {κ : (Fin N ⊕ Fin N) ⊕ Fin m → ℝ}
    {G₁ : Matrix (Fin T) (Fin N ⊕ Fin N) ℝ} {G₂ : Matrix (Fin T) (Fin m) ℝ}
    (hrich : IsRichDataFactorization Y₀ V₀ Q₀ U₀ κ (partitionMatrixG G₁ G₂)) :
    extendedA N + (stackXY Y₁ V₁ - extendedA N * stackXY Y₀ V₀) * G₁ =
        closedLoopMatrixM Y₁ V₁ G₁ ∧
      (stackXY Y₁ V₁ - extendedA N * stackXY Y₀ V₀) * G₂ =
        closedLoopMatrixN Y₁ V₁ G₂ := by
  obtain ⟨h1, h2⟩ := hrich.stackXY_mul_blocks
  constructor
  · rw [Matrix.sub_mul, Matrix.mul_assoc, h1, Matrix.mul_one, add_sub_cancel,
      closedLoopMatrixM_def]
  · rw [Matrix.sub_mul, Matrix.mul_assoc, h2, Matrix.mul_zero, sub_zero, closedLoopMatrixN_def]

private lemma smul_eq_vecMulVec_mulVec {α β : Type*} [Fintype β]
    (b : α → ℝ) (u w : β → ℝ) :
    (u ⬝ᵥ w) • b = vecMulVec b u *ᵥ w := by
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, vecMulVec_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma transpose_mulVec_dotProduct {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (u : α → ℝ) (v : β → ℝ) :
    (Mᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (M *ᵥ v) := by
  simp only [mulVec, dotProduct, transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Lemma 2 (`\label{data-dependent-outp-feedback-repr}`, lines 642–842)**:
whenever the data matrices satisfy identity `(15)` and
$(\kappa, G)$ with $G = [G_1 \;\; G_2]$ satisfies relation `(16)`, the
closed-loop dynamics `(13)` equals
$M \begin{bmatrix} w \\ \xi \end{bmatrix} + N Q(w, \xi)$ with $M = \mathcal{X}_1 G_1$ and
$N = \mathcal{X}_1 G_2$. -/
theorem dataDependent_closedLoop_repr {N m T : ℕ}
    {Y₀ V₀ Y₁ V₁ : Matrix (Fin N) (Fin T) ℝ} {Q₀ : Matrix (Fin m) (Fin T) ℝ}
    {U₀ : Fin T → ℝ}
    {Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ)}
    {α κ : (Fin N ⊕ Fin N) ⊕ Fin m → ℝ}
    {G₁ : Matrix (Fin T) (Fin N ⊕ Fin N) ℝ} {G₂ : Matrix (Fin T) (Fin m) ℝ}
    (hid : stackXY Y₁ V₁ =
      extendedA N * stackXY Y₀ V₀ + vecMulVec (extendedB1 N) U₀ +
        vecMulVec (extendedB2 N) ((stackZ0 Y₀ V₀ Q₀)ᵀ *ᵥ α))
    (hrich : IsRichDataFactorization Y₀ V₀ Q₀ U₀ κ (partitionMatrixG G₁ G₂))
    (z : Fin N ⊕ Fin N → ℝ) :
    dictExtendedClosedLoopStep Q α κ z =
      closedLoopMatrixM Y₁ V₁ G₁ *ᵥ z +
        closedLoopMatrixN Y₁ V₁ G₂ *ᵥ Q (z ∘ Sum.inl) (z ∘ Sum.inr) := by
  let Z := dictionaryVec Q (z ∘ Sum.inl) (z ∘ Sum.inr)
  let G := partitionMatrixG G₁ G₂
  have hz_sum : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by
    ext idx; rcases idx with i | i <;> rfl
  have hZ_eq : Z = Sum.elim z (Q (z ∘ Sum.inl) (z ∘ Sum.inr)) := by
    dsimp [Z, dictionaryVec]
    rw [hz_sum]
  have hGZ : stackZ0 Y₀ V₀ Q₀ *ᵥ (G *ᵥ Z) = Z := by
    rw [mulVec_mulVec, hrich.2, one_mulVec]
  have hκZ : feedbackControl Q κ (z ∘ Sum.inl) (z ∘ Sum.inr) = U₀ ⬝ᵥ (G *ᵥ Z) := by
    rw [feedbackControl_def, hrich.1]
    exact transpose_mulVec_dotProduct G U₀ Z
  have hαZ : α ⬝ᵥ Z = ((stackZ0 Y₀ V₀ Q₀)ᵀ *ᵥ α) ⬝ᵥ (G *ᵥ Z) := by
    nth_rw 1 [← hGZ]
    exact (transpose_mulVec_dotProduct (stackZ0 Y₀ V₀ Q₀) α (G *ᵥ Z)).symm
  have hB1 : (U₀ ⬝ᵥ (G *ᵥ Z)) • extendedB1 N = vecMulVec (extendedB1 N) U₀ *ᵥ (G *ᵥ Z) :=
    smul_eq_vecMulVec_mulVec (extendedB1 N) U₀ (G *ᵥ Z)
  have hB2 : (((stackZ0 Y₀ V₀ Q₀)ᵀ *ᵥ α) ⬝ᵥ (G *ᵥ Z)) • extendedB2 N =
      vecMulVec (extendedB2 N) ((stackZ0 Y₀ V₀ Q₀)ᵀ *ᵥ α) *ᵥ (G *ᵥ Z) :=
    smul_eq_vecMulVec_mulVec (extendedB2 N) ((stackZ0 Y₀ V₀ Q₀)ᵀ *ᵥ α) (G *ᵥ Z)
  have hblocks := hrich.stackXY_mul_blocks
  have hX0_GZ : stackXY Y₀ V₀ *ᵥ (G *ᵥ Z) = z := by
    rw [hZ_eq, partitionMatrixG_mulVec_sumElim, mulVec_add, mulVec_mulVec, hblocks.1,
      one_mulVec, mulVec_mulVec, hblocks.2, zero_mulVec, add_zero]
  have hX1_GZ : stackXY Y₁ V₁ *ᵥ (G *ᵥ Z) =
      closedLoopMatrixM Y₁ V₁ G₁ *ᵥ z +
        closedLoopMatrixN Y₁ V₁ G₂ *ᵥ Q (z ∘ Sum.inl) (z ∘ Sum.inr) := by
    rw [hZ_eq, partitionMatrixG_mulVec_sumElim, mulVec_add, mulVec_mulVec, mulVec_mulVec,
      closedLoopMatrixM_def, closedLoopMatrixN_def]
  rw [dictExtendedClosedLoopStep, hκZ, hαZ, hB1, hB2, ← hX1_GZ, hid, add_mulVec, add_mulVec,
    ← mulVec_mulVec, hX0_GZ]

/-- **Lemma 2 for the actual closed-loop system `(19)` on the extended domain**:
under Assumptions 1, 2, 3 (`IsUniformlyObservableOn`, `IsDictionarySpanOn`, and the dataset
identity `(15)`), if $(\kappa, G)$ with $G = [G_1 \;\; G_2]$ satisfies `(16)`, then for every
$\xi \in \mathcal{U}^N$ and $w \in \Phi_N(\mathcal{X}, \xi_{[0, N - 2]})$, the actual closed-loop
step `(19)` satisfies
$[w^+; \xi^+] = M [w; \xi] + N Q(w, \xi)$. -/
theorem actualExtendedClosedLoopStep_eq_dataDependent {n N m T : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {h : (Fin n → ℝ) → ℝ}
    {𝒳 : Set (Fin n → ℝ)} {𝒰 : Set ℝ}
    {Y₀ V₀ Y₁ V₁ : Matrix (Fin N) (Fin T) ℝ} {Q₀ : Matrix (Fin m) (Fin T) ℝ}
    {U₀ : Fin T → ℝ}
    {Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ)}
    {α κ : (Fin N ⊕ Fin N) ⊕ Fin m → ℝ}
    {G₁ : Matrix (Fin T) (Fin N ⊕ Fin N) ℝ} {G₂ : Matrix (Fin T) (Fin m) ℝ}
    (hdict : IsDictionarySpanOn f h 𝒳 𝒰 Q α)
    (hid : stackXY Y₁ V₁ =
      extendedA N * stackXY Y₀ V₀ + vecMulVec (extendedB1 N) U₀ +
        vecMulVec (extendedB2 N) ((stackZ0 Y₀ V₀ Q₀)ᵀ *ᵥ α))
    (hrich : IsRichDataFactorization Y₀ V₀ Q₀ U₀ κ (partitionMatrixG G₁ G₂))
    {z : Fin N ⊕ Fin N → ℝ}
    (hdom : InExtendedDomain f h 𝒳 𝒰 N (z ∘ Sum.inl) (z ∘ Sum.inr)) :
    actualExtendedClosedLoopStep f h 𝒳 Q κ z =
      closedLoopMatrixM Y₁ V₁ G₁ *ᵥ z +
        closedLoopMatrixN Y₁ V₁ G₂ *ᵥ Q (z ∘ Sum.inl) (z ∘ Sum.inr) := by
  rw [actualExtendedClosedLoopStep_eq_dictExtendedClosedLoopStep hdict hdom,
    dataDependent_closedLoop_repr hid hrich]

end Papers.arxiv_2309_09208
