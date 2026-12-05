module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Carter Hinsley, James Scully,
Andrey L. Shilnikov, "Bifurcation structure of interval maps with orbits homoclinic to a
saddle-focus", arXiv:2307.14518 (v1), https://arxiv.org/abs/2307.14518v1. Original paper
copyright (c) 2023 Carter Hinsley, James Scully, Andrey L. Shilnikov, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2307_14518.LempelZiv
public import Papers.arxiv_2307_14518.SaddleFocusMap

/-!
# Homoclinic Orbits and Symbolic Excursion Coding

Formalization of separatrix iterates, degree-$n$ homoclinic orbits, one-sided vs two-sided
homoclinic decompositions, zero-truncating binary excursion words, and the dyadic parameter
invariant $K(\rho, \mu)$ for the $\mathbb{Z}_2$-symmetric saddle-focus return map in
Carter Hinsley, James Scully, and Andrey L. Shilnikov, *Bifurcation structure of interval maps
with orbits homoclinic to a saddle-focus* (`arXiv:2307.14518v1`).

## Main declarations

- `Papers.arxiv_2307_14518.separatrixIter`, `Papers.arxiv_2307_14518.IsHomoclinicOrbit`,
  `Papers.arxiv_2307_14518.isHomoclinicOrbit_two_iff`,
  `Papers.arxiv_2307_14518.isHomoclinicOrbit_three_iff`,
  `Papers.arxiv_2307_14518.IsOneSidedHomoclinic`,
  `Papers.arxiv_2307_14518.isOneSidedHomoclinic_two_iff`,
  `Papers.arxiv_2307_14518.IsTwoSidedHomoclinic`,
  `Papers.arxiv_2307_14518.isOneSidedHomoclinic_or_isTwoSidedHomoclinic`,
  `Papers.arxiv_2307_14518.not_isTwoSidedHomoclinic_two`: forward iterates $f^{[k]}(\mu)$ of
  the unstable separatrix landing point, degree-$n$ homoclinic orbits, secondary and tertiary
  characterizations, and the disjoint partition into one-sided and two-sided homoclinic orbits.
- `Papers.arxiv_2307_14518.symbolicStream`, `Papers.arxiv_2307_14518.symbolicTakeAux`,
  `Papers.arxiv_2307_14518.symbolicSequence`,
  `Papers.arxiv_2307_14518.symbolicSequence_eq_prefixWord_of_forall_ne_zero`,
  `Papers.arxiv_2307_14518.symbolicSequence_eq_prefixWord_of_isHomoclinicOrbit`,
  `Papers.arxiv_2307_14518.length_symbolicSequence_of_isHomoclinicOrbit`,
  `Papers.arxiv_2307_14518.symbolicSequence_of_isHomoclinicOrbit_two`,
  `Papers.arxiv_2307_14518.symbolicSequence_of_isOneSidedHomoclinic`,
  `Papers.arxiv_2307_14518.symbolicSequence_of_isTwoSidedHomoclinic_three`,
  `Papers.arxiv_2307_14518.take_three_symbolicSequence_of_sign_eq`,
  `Papers.arxiv_2307_14518.take_three_symbolicSequence_of_sign_eq_neg`,
  `Papers.arxiv_2307_14518.parameterCodeK`, `Papers.arxiv_2307_14518.parameterCodeK_mem_Icc`:
  infinite and zero-truncating excursion sequences, exact word terminations (`[11]`, `[111]`,
  `[110]`), third-symbol dichotomy across secondary homoclinic curves, and the dyadic parameter
  code $K(\rho, \mu) \in [0, 1]$.

## Source correspondence

Corresponds to `sharkovsky_submission.tex` (`arXiv:2307.14518v1`):
- Symbolic coding of one-sided and two-sided homoclinic excursions, sequence termination at $0$,
  and dyadic parameter embedding $K(\rho, \mu)$ (Sections I and II.A–B, lines 166–179, 195–228):
  `separatrixIter`, `IsHomoclinicOrbit`, `IsOneSidedHomoclinic`, `IsTwoSidedHomoclinic`,
  `symbolicStream`, `symbolicSequence`, `parameterCodeK`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2307_14518

open Filter Function Set
open scoped Topology

/-! ### 1. Separatrix iterates and degree-$n$ homoclinic orbits -/

section HomoclinicOrbits

/-- The $k$-th forward iterate $f^{[k]}(\mu)$ of the positive-excursion splitting point $x_1 = \mu$
under `saddleFocusMap μ ρ ω φ` ($k = 0$ corresponds to $x_1 = \mu$, $k = 1$ to $x_2 = f(\mu)$,
and $k = 2$ to $x_3 = f(f(\mu))$). -/
noncomputable def separatrixIter (μ ρ ω φ : ℝ) (k : ℕ) : ℝ :=
  (saddleFocusMap μ ρ ω φ)^[k] μ

theorem separatrixIter_def (μ ρ ω φ : ℝ) (k : ℕ) :
    separatrixIter μ ρ ω φ k = (saddleFocusMap μ ρ ω φ)^[k] μ :=
  rfl

@[simp, grind =]
theorem separatrixIter_zero (μ ρ ω φ : ℝ) : separatrixIter μ ρ ω φ 0 = μ :=
  rfl

@[simp, grind =]
theorem separatrixIter_succ (μ ρ ω φ : ℝ) (k : ℕ) :
    separatrixIter μ ρ ω φ (k + 1) = saddleFocusMap μ ρ ω φ (separatrixIter μ ρ ω φ k) :=
  Function.iterate_succ_apply' (saddleFocusMap μ ρ ω φ) k μ

/-- A parameter quadruple $(\mu, \rho, \omega, \phi)$ exhibits a homoclinic orbit of degree
$n \ge 2$ when $\mu \neq 0$, all pre-landing iterates $f^{[k]}(\mu)$ for $k < n - 1$ are nonzero,
and $f^{[n-1]}(\mu) = 0$. -/
def IsHomoclinicOrbit (μ ρ ω φ : ℝ) (n : ℕ) : Prop :=
  2 ≤ n ∧ μ ≠ 0 ∧ (∀ k < n - 1, separatrixIter μ ρ ω φ k ≠ 0) ∧
    separatrixIter μ ρ ω φ (n - 1) = 0

theorem isHomoclinicOrbit_def (μ ρ ω φ : ℝ) (n : ℕ) :
    IsHomoclinicOrbit μ ρ ω φ n =
      (2 ≤ n ∧ μ ≠ 0 ∧ (∀ k < n - 1, separatrixIter μ ρ ω φ k ≠ 0) ∧
        separatrixIter μ ρ ω φ (n - 1) = 0) :=
  rfl

@[simp, grind =]
theorem isHomoclinicOrbit_iff {μ ρ ω φ : ℝ} {n : ℕ} :
    IsHomoclinicOrbit μ ρ ω φ n ↔
      2 ≤ n ∧ μ ≠ 0 ∧ (∀ k < n - 1, separatrixIter μ ρ ω φ k ≠ 0) ∧
        separatrixIter μ ρ ω φ (n - 1) = 0 :=
  Iff.rfl

/-- Secondary homoclinic orbits ($n = 2$) are precisely nonzero splitting values $\mu \neq 0$ mapped
to $0$ in one iterate of `saddleFocusMap`. -/
theorem isHomoclinicOrbit_two_iff {μ ρ ω φ : ℝ} :
    IsHomoclinicOrbit μ ρ ω φ 2 ↔ μ ≠ 0 ∧ saddleFocusMap μ ρ ω φ μ = 0 := by
  rw [isHomoclinicOrbit_iff]
  constructor
  · rintro ⟨_, hμ, _, h1⟩
    simp only [separatrixIter_succ, separatrixIter_zero] at h1
    exact ⟨hμ, h1⟩
  · rintro ⟨hμ, h1⟩
    refine ⟨le_rfl, hμ, fun k hk ↦ ?_, ?_⟩
    · obtain rfl : k = 0 := by omega
      simpa only [separatrixIter_zero] using hμ
    · simpa only [separatrixIter_succ, separatrixIter_zero] using h1

/-- Tertiary homoclinic orbits ($n = 3$) are precisely nonzero splitting values $\mu \neq 0$ whose
first iterate $f(\mu)$ is nonzero and whose second iterate $f(f(\mu))$ equals $0$. -/
theorem isHomoclinicOrbit_three_iff {μ ρ ω φ : ℝ} :
    IsHomoclinicOrbit μ ρ ω φ 3 ↔
      μ ≠ 0 ∧ saddleFocusMap μ ρ ω φ μ ≠ 0 ∧
        saddleFocusMap μ ρ ω φ (saddleFocusMap μ ρ ω φ μ) = 0 := by
  rw [isHomoclinicOrbit_iff]
  constructor
  · rintro ⟨_, hμ, hne, h2⟩
    have h1 : saddleFocusMap μ ρ ω φ μ ≠ 0 := by
      simpa only [separatrixIter_succ, separatrixIter_zero] using hne 1 (by omega)
    simp only [separatrixIter_succ, separatrixIter_zero] at h2
    exact ⟨hμ, h1, h2⟩
  · rintro ⟨hμ, h1, h2⟩
    refine ⟨by omega, hμ, fun k hk ↦ ?_, ?_⟩
    · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · simpa only [separatrixIter_zero] using hμ
      · simpa only [separatrixIter_succ, separatrixIter_zero] using h1
    · simpa only [separatrixIter_succ, separatrixIter_zero] using h2

/-- A degree-$n$ homoclinic orbit is one-sided if every nonzero excursion iterate prior to hitting
the origin lies on the same side of $0$ as $\mu$. -/
def IsOneSidedHomoclinic (μ ρ ω φ : ℝ) (n : ℕ) : Prop :=
  IsHomoclinicOrbit μ ρ ω φ n ∧
    ∀ k < n - 1, Real.sign (separatrixIter μ ρ ω φ k) = Real.sign μ

theorem isOneSidedHomoclinic_def (μ ρ ω φ : ℝ) (n : ℕ) :
    IsOneSidedHomoclinic μ ρ ω φ n =
      (IsHomoclinicOrbit μ ρ ω φ n ∧
        ∀ k < n - 1, Real.sign (separatrixIter μ ρ ω φ k) = Real.sign μ) :=
  rfl

@[simp, grind =]
theorem isOneSidedHomoclinic_iff {μ ρ ω φ : ℝ} {n : ℕ} :
    IsOneSidedHomoclinic μ ρ ω φ n ↔
      IsHomoclinicOrbit μ ρ ω φ n ∧
        ∀ k < n - 1, Real.sign (separatrixIter μ ρ ω φ k) = Real.sign μ :=
  Iff.rfl

/-- Every secondary homoclinic orbit ($n = 2$) is automatically one-sided because its only nonzero
excursion iterate before landing at $0$ is $x_1 = \mu$. -/
theorem isOneSidedHomoclinic_two_iff {μ ρ ω φ : ℝ} :
    IsOneSidedHomoclinic μ ρ ω φ 2 ↔ IsHomoclinicOrbit μ ρ ω φ 2 := by
  rw [isOneSidedHomoclinic_iff]
  refine ⟨And.left, fun h ↦ ⟨h, fun k hk ↦ ?_⟩⟩
  obtain rfl : k = 0 := by omega
  simp

/-- A degree-$n$ homoclinic orbit is two-sided if at least one nonzero excursion iterate prior to
hitting the origin has sign opposite to $\mu$. -/
def IsTwoSidedHomoclinic (μ ρ ω φ : ℝ) (n : ℕ) : Prop :=
  IsHomoclinicOrbit μ ρ ω φ n ∧
    ∃ k < n - 1, Real.sign (separatrixIter μ ρ ω φ k) = -Real.sign μ

theorem isTwoSidedHomoclinic_def (μ ρ ω φ : ℝ) (n : ℕ) :
    IsTwoSidedHomoclinic μ ρ ω φ n =
      (IsHomoclinicOrbit μ ρ ω φ n ∧
        ∃ k < n - 1, Real.sign (separatrixIter μ ρ ω φ k) = -Real.sign μ) :=
  rfl

@[simp, grind =]
theorem isTwoSidedHomoclinic_iff {μ ρ ω φ : ℝ} {n : ℕ} :
    IsTwoSidedHomoclinic μ ρ ω φ n ↔
      IsHomoclinicOrbit μ ρ ω φ n ∧
        ∃ k < n - 1, Real.sign (separatrixIter μ ρ ω φ k) = -Real.sign μ :=
  Iff.rfl

private lemma sign_eq_or_eq_neg_of_ne_zero {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.sign x = Real.sign y ∨ Real.sign x = -Real.sign y := by
  rcases Real.sign_apply_eq_of_ne_zero x hx with hsx | hsx <;>
    rcases Real.sign_apply_eq_of_ne_zero y hy with hsy | hsy <;>
    simp [hsx, hsy]

/-- Every degree-$n$ homoclinic orbit is either one-sided or two-sided. -/
theorem isOneSidedHomoclinic_or_isTwoSidedHomoclinic {μ ρ ω φ : ℝ} {n : ℕ}
    (h : IsHomoclinicOrbit μ ρ ω φ n) :
    IsOneSidedHomoclinic μ ρ ω φ n ∨ IsTwoSidedHomoclinic μ ρ ω φ n := by
  classical
  by_cases hall : ∀ k < n - 1, Real.sign (separatrixIter μ ρ ω φ k) = Real.sign μ
  · exact Or.inl ⟨h, hall⟩
  · push Not at hall
    rcases hall with ⟨k, hk, hne⟩
    obtain ⟨_, hμ, hkne, _⟩ := isHomoclinicOrbit_iff.mp h
    rcases sign_eq_or_eq_neg_of_ne_zero (hkne k hk) hμ with heq | hneg
    · exact absurd heq hne
    · exact Or.inr ⟨h, k, hk, hneg⟩

/-- One-sided and two-sided homoclinic orbits are mutually exclusive. -/
theorem not_isOneSidedHomoclinic_and_isTwoSidedHomoclinic {μ ρ ω φ : ℝ} {n : ℕ} :
    ¬ (IsOneSidedHomoclinic μ ρ ω φ n ∧ IsTwoSidedHomoclinic μ ρ ω φ n) := by
  rintro ⟨⟨h, hall⟩, ⟨_, k, hk, hneg⟩⟩
  have hμ : μ ≠ 0 := (isHomoclinicOrbit_iff.mp h).2.1
  have hsμ : Real.sign μ ≠ 0 := mt Real.sign_eq_zero_iff.mp hμ
  have heq : Real.sign μ = -Real.sign μ := (hall k hk).symm.trans hneg
  exact hsμ (by linarith)

/-- No secondary homoclinic orbit ($n = 2$) is two-sided under the positive-excursion convention. -/
theorem not_isTwoSidedHomoclinic_two {μ ρ ω φ : ℝ} : ¬ IsTwoSidedHomoclinic μ ρ ω φ 2 := by
  intro h2
  have h1 : IsOneSidedHomoclinic μ ρ ω φ 2 := isOneSidedHomoclinic_two_iff.mpr h2.1
  exact not_isOneSidedHomoclinic_and_isTwoSidedHomoclinic ⟨h1, h2⟩

end HomoclinicOrbits

/-! ### 2. Symbolic excursion coding and dyadic parameter embedding -/

section SymbolicCoding

/-- Infinite binary excursion stream originating on the $+\mu$ branch: index $0$ emits `true` for
the initial $+\mu$ branch selection, and index $k + 1$ records whether the $k$-th separatrix
iterate has the same sign as $\mu$. -/
noncomputable def symbolicStream (μ ρ ω φ : ℝ) : ℕ → Bool
  | 0 => true
  | k + 1 => decide (Real.sign (separatrixIter μ ρ ω φ k) = Real.sign μ)

theorem symbolicStream_def (μ ρ ω φ : ℝ) (n : ℕ) :
    symbolicStream μ ρ ω φ n =
      match n with
      | 0 => true
      | k + 1 => decide (Real.sign (separatrixIter μ ρ ω φ k) = Real.sign μ) := by
  cases n <;> rfl

@[simp, grind =]
theorem symbolicStream_zero (μ ρ ω φ : ℝ) : symbolicStream μ ρ ω φ 0 = true :=
  rfl

@[simp, grind =]
theorem symbolicStream_succ (μ ρ ω φ : ℝ) (k : ℕ) :
    symbolicStream μ ρ ω φ (k + 1) =
      decide (Real.sign (separatrixIter μ ρ ω φ k) = Real.sign μ) :=
  rfl

/-- Because $x_1 = \mu$ trivially shares the sign of $\mu$, the second symbol of
`symbolicStream` is always `true`. -/
theorem symbolicStream_one (μ ρ ω φ : ℝ) : symbolicStream μ ρ ω φ 1 = true := by
  simp

/-- Auxiliary truncating excursion encoder starting from iterate index `k` for at most `m` steps,
terminating immediately upon encountering `separatrixIter μ ρ ω φ k = 0`. -/
noncomputable def symbolicTakeAux (μ ρ ω φ : ℝ) : ℕ → ℕ → List Bool
  | _, 0 => []
  | k, m + 1 =>
    if separatrixIter μ ρ ω φ k = 0 then
      []
    else
      decide (Real.sign (separatrixIter μ ρ ω φ k) = Real.sign μ) ::
        symbolicTakeAux μ ρ ω φ (k + 1) m

theorem symbolicTakeAux_def (μ ρ ω φ : ℝ) (k m : ℕ) :
    symbolicTakeAux μ ρ ω φ k m =
      match m with
      | 0 => []
      | m' + 1 =>
        if separatrixIter μ ρ ω φ k = 0 then
          []
        else
          decide (Real.sign (separatrixIter μ ρ ω φ k) = Real.sign μ) ::
            symbolicTakeAux μ ρ ω φ (k + 1) m' := by
  cases m <;> rfl

@[simp, grind =]
theorem symbolicTakeAux_zero (μ ρ ω φ : ℝ) (k : ℕ) : symbolicTakeAux μ ρ ω φ k 0 = [] :=
  rfl

@[simp, grind =]
theorem symbolicTakeAux_succ (μ ρ ω φ : ℝ) (k m : ℕ) :
    symbolicTakeAux μ ρ ω φ k (m + 1) =
      if separatrixIter μ ρ ω φ k = 0 then
        []
      else
        decide (Real.sign (separatrixIter μ ρ ω φ k) = Real.sign μ) ::
          symbolicTakeAux μ ρ ω φ (k + 1) m :=
  rfl

/-- Finite excursion word of horizon `N`, emitting `true` at step $0$ (when $1 \le N$) and
recording excursion signs for $k = 0, \dots, N - 2$ until either horizon `N` is reached or an
iterate hits the origin $0$. -/
noncomputable def symbolicSequence (μ ρ ω φ : ℝ) : ℕ → List Bool
  | 0 => []
  | m + 1 => true :: symbolicTakeAux μ ρ ω φ 0 m

theorem symbolicSequence_def (μ ρ ω φ : ℝ) (N : ℕ) :
    symbolicSequence μ ρ ω φ N =
      match N with
      | 0 => []
      | m + 1 => true :: symbolicTakeAux μ ρ ω φ 0 m := by
  cases N <;> rfl

@[simp, grind =]
theorem symbolicSequence_zero (μ ρ ω φ : ℝ) : symbolicSequence μ ρ ω φ 0 = [] :=
  rfl

@[simp, grind =]
theorem symbolicSequence_succ (μ ρ ω φ : ℝ) (m : ℕ) :
    symbolicSequence μ ρ ω φ (m + 1) = true :: symbolicTakeAux μ ρ ω φ 0 m :=
  rfl

/-- For $\mu \neq 0$ and $2 \le N$, the finite excursion word begins with `[true, true]`
(`[11]`). -/
theorem symbolicSequence_take_two_of_ne_zero {μ ρ ω φ : ℝ} (hμ : μ ≠ 0) {N : ℕ} (hN : 2 ≤ N) :
    (symbolicSequence μ ρ ω φ N).take 2 = [true, true] := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  simp [hμ]

private lemma symbolicTakeAux_eq_ofFn_of_forall_ne_zero {μ ρ ω φ : ℝ} (j m : ℕ)
    (hne : ∀ i < m, separatrixIter μ ρ ω φ (j + i) ≠ 0) :
    symbolicTakeAux μ ρ ω φ j m =
      List.ofFn fun i : Fin m ↦ symbolicStream μ ρ ω φ (j + 1 + i.val) := by
  induction m generalizing j with
  | zero => simp
  | succ m ih =>
    have hj0 : separatrixIter μ ρ ω φ j ≠ 0 := by simpa using hne 0 (Nat.zero_lt_succ m)
    simp only [symbolicTakeAux_succ, hj0, ↓reduceIte, List.ofFn_succ, Fin.val_zero, add_zero,
      symbolicStream_succ]
    rw [ih (j + 1) fun i hi ↦ ?_]
    · congr 2
      ext i
      rw [Fin.val_succ]
      congr 1
      omega
    · simpa [Nat.add_assoc, Nat.add_comm 1 i] using hne (i + 1) (Nat.succ_lt_succ hi)

/-- When none of the first $N - 1$ separatrix iterates hits $0$, `symbolicSequence` agrees
with the length-$N$ prefix of `symbolicStream`. -/
theorem symbolicSequence_eq_prefixWord_of_forall_ne_zero {μ ρ ω φ : ℝ} {N : ℕ}
    (hne : ∀ k < N - 1, separatrixIter μ ρ ω φ k ≠ 0) :
    symbolicSequence μ ρ ω φ N = prefixWord (symbolicStream μ ρ ω φ) N := by
  cases N with
  | zero => simp
  | succ m =>
    rw [symbolicSequence_succ, prefixWord_def, List.ofFn_succ, Fin.val_zero, symbolicStream_zero]
    congr 1
    rw [symbolicTakeAux_eq_ofFn_of_forall_ne_zero 0 m (by simpa using hne)]
    congr 1
    ext i
    simp [Nat.add_comm]

private lemma symbolicTakeAux_eq_of_zero_at {μ ρ ω φ : ℝ} (j d r : ℕ)
    (hne : ∀ i < d, separatrixIter μ ρ ω φ (j + i) ≠ 0)
    (hzero : separatrixIter μ ρ ω φ (j + d) = 0) :
    symbolicTakeAux μ ρ ω φ j (d + r) = symbolicTakeAux μ ρ ω φ j d := by
  induction d generalizing j with
  | zero =>
    cases r with
    | zero => rfl
    | succ r => simp [by simpa using hzero]
  | succ d ih =>
    have hj0 : separatrixIter μ ρ ω φ j ≠ 0 := by simpa using hne 0 (Nat.zero_lt_succ d)
    have hstep : d + 1 + r = (d + r) + 1 := by omega
    rw [hstep]
    simp only [symbolicTakeAux_succ, hj0, ↓reduceIte]
    congr 1
    refine ih (j + 1) (fun i hi ↦ ?_) ?_
    · simpa [Nat.add_assoc, Nat.add_comm 1 i] using hne (i + 1) (Nat.succ_lt_succ hi)
    · simpa [Nat.add_assoc, Nat.add_comm 1 d] using hzero

/-- On a degree-$n$ homoclinic orbit with horizon $n \le N$, `symbolicSequence` terminates
at the $n$-th step as the length-$n$ prefix of `symbolicStream`. -/
theorem symbolicSequence_eq_prefixWord_of_isHomoclinicOrbit {μ ρ ω φ : ℝ} {n N : ℕ}
    (h : IsHomoclinicOrbit μ ρ ω φ n) (hnN : n ≤ N) :
    symbolicSequence μ ρ ω φ N = prefixWord (symbolicStream μ ρ ω φ) n := by
  obtain ⟨hn2, _, hne, hzero⟩ := isHomoclinicOrbit_iff.mp h
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 2 := ⟨n - 2, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, N = d + 2 + r := ⟨N - (d + 2), by omega⟩
  have hN_eq : d + 2 + r = (d + 1 + r) + 1 := by omega
  rw [hN_eq, symbolicSequence_succ,
    symbolicTakeAux_eq_of_zero_at 0 (d + 1) r (by simpa using hne) (by simpa using hzero),
    ← symbolicSequence_succ]
  exact symbolicSequence_eq_prefixWord_of_forall_ne_zero hne

/-- On a degree-$n$ homoclinic orbit with $n \le N$, the truncated excursion sequence has exact
length $n$. -/
theorem length_symbolicSequence_of_isHomoclinicOrbit {μ ρ ω φ : ℝ} {n N : ℕ}
    (h : IsHomoclinicOrbit μ ρ ω φ n) (hnN : n ≤ N) :
    (symbolicSequence μ ρ ω φ N).length = n := by
  rw [symbolicSequence_eq_prefixWord_of_isHomoclinicOrbit h hnN, length_prefixWord]

/-- Secondary homoclinic orbits ($n = 2$) terminate with exact symbolic code `[true, true]`
(`[11]`) for every horizon $N \ge 2$. -/
theorem symbolicSequence_of_isHomoclinicOrbit_two {μ ρ ω φ : ℝ} {N : ℕ}
    (h : IsHomoclinicOrbit μ ρ ω φ 2) (hN : 2 ≤ N) :
    symbolicSequence μ ρ ω φ N = [true, true] := by
  rw [symbolicSequence_eq_prefixWord_of_isHomoclinicOrbit h hN, prefixWord_def]
  simp [List.ofFn_succ]

/-- One-sided degree-$n$ homoclinic orbits terminate as the all-`true` word of length $n$ for every
horizon $N \ge n$. -/
theorem symbolicSequence_of_isOneSidedHomoclinic {μ ρ ω φ : ℝ} {n N : ℕ}
    (h : IsOneSidedHomoclinic μ ρ ω φ n) (hnN : n ≤ N) :
    symbolicSequence μ ρ ω φ N = List.replicate n true := by
  obtain ⟨hhomo, hsign⟩ := isOneSidedHomoclinic_iff.mp h
  rw [symbolicSequence_eq_prefixWord_of_isHomoclinicOrbit hhomo hnN, prefixWord_def]
  refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
  simp only [List.length_ofFn] at hi1
  simp only [List.getElem_ofFn, List.getElem_replicate]
  cases i with
  | zero => rfl
  | succ k =>
    simp only [symbolicStream_succ, decide_eq_true_eq]
    exact hsign k (by omega)

/-- One-sided tertiary homoclinic orbits ($n = 3$) terminate with symbolic code
`[true, true, true]` (`[111]`) for every horizon $N \ge 3$. -/
theorem symbolicSequence_of_isOneSidedHomoclinic_three {μ ρ ω φ : ℝ} {N : ℕ}
    (h : IsOneSidedHomoclinic μ ρ ω φ 3) (hN : 3 ≤ N) :
    symbolicSequence μ ρ ω φ N = [true, true, true] := by
  simpa using symbolicSequence_of_isOneSidedHomoclinic h hN

/-- Two-sided tertiary homoclinic orbits ($n = 3$) terminate with symbolic code
`[true, true, false]` (`[110]`) for every horizon $N \ge 3$. -/
theorem symbolicSequence_of_isTwoSidedHomoclinic_three {μ ρ ω φ : ℝ} {N : ℕ}
    (h : IsTwoSidedHomoclinic μ ρ ω φ 3) (hN : 3 ≤ N) :
    symbolicSequence μ ρ ω φ N = [true, true, false] := by
  obtain ⟨hhomo, k, hk, hneg⟩ := isTwoSidedHomoclinic_iff.mp h
  obtain ⟨hμ, _, _⟩ := isHomoclinicOrbit_three_iff.mp hhomo
  have hsμ : Real.sign μ ≠ 0 := mt Real.sign_eq_zero_iff.mp hμ
  have hk1 : k = 1 := by
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simp only [separatrixIter_zero] at hneg
      exact absurd (by linarith : Real.sign μ = 0) hsμ
    · rfl
  subst hk1
  have hneq : Real.sign (separatrixIter μ ρ ω φ 1) ≠ Real.sign μ := by
    rw [hneg]
    intro heq
    exact hsμ (by linarith)
  rw [symbolicSequence_eq_prefixWord_of_isHomoclinicOrbit hhomo hN, prefixWord_def]
  simp only [List.ofFn_succ, Fin.val_zero, Fin.val_succ, symbolicStream_zero, symbolicStream_succ,
    separatrixIter_zero, decide_true, List.ofFn_zero, decide_eq_false_iff_not.mpr hneq]

/-- When $\mu \neq 0$, $3 \le N$, and the first iterate $f(\mu)$ shares the sign of $\mu$, the first
three symbols of `symbolicSequence` are `[true, true, true]` (`[111...]`). -/
theorem take_three_symbolicSequence_of_sign_eq {μ ρ ω φ : ℝ} (hμ : μ ≠ 0) {N : ℕ} (hN : 3 ≤ N)
    (hs : Real.sign (saddleFocusMap μ ρ ω φ μ) = Real.sign μ) :
    (symbolicSequence μ ρ ω φ N).take 3 = [true, true, true] := by
  have hsμ : Real.sign μ ≠ 0 := mt Real.sign_eq_zero_iff.mp hμ
  have hg_ne : saddleFocusMap μ ρ ω φ μ ≠ 0 := by
    intro hg0
    rw [hg0, Real.sign_zero] at hs
    exact hsμ hs.symm
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
  simp only [symbolicSequence_succ, symbolicTakeAux_succ, separatrixIter_zero, separatrixIter_succ,
    hμ, hg_ne, ↓reduceIte, hs, decide_true, List.take_succ_cons, List.take_zero]

/-- When $\mu \neq 0$, $3 \le N$, and the first iterate $f(\mu)$ has sign opposite to $\mu$, the
first three symbols of `symbolicSequence` are `[true, true, false]` (`[110...]`). -/
theorem take_three_symbolicSequence_of_sign_eq_neg {μ ρ ω φ : ℝ} (hμ : μ ≠ 0) {N : ℕ} (hN : 3 ≤ N)
    (hs : Real.sign (saddleFocusMap μ ρ ω φ μ) = -Real.sign μ) :
    (symbolicSequence μ ρ ω φ N).take 3 = [true, true, false] := by
  have hsμ : Real.sign μ ≠ 0 := mt Real.sign_eq_zero_iff.mp hμ
  have hg_ne : saddleFocusMap μ ρ ω φ μ ≠ 0 := by
    intro hg0
    rw [hg0, Real.sign_zero] at hs
    exact hsμ (by linarith)
  have hs_ne : Real.sign (saddleFocusMap μ ρ ω φ μ) ≠ Real.sign μ := by
    rw [hs]
    intro heq
    exact hsμ (by linarith)
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
  simp only [symbolicSequence_succ, symbolicTakeAux_succ, separatrixIter_zero, separatrixIter_succ,
    hμ, hg_ne, ↓reduceIte, decide_true, decide_eq_false_iff_not.mpr hs_ne, List.take_succ_cons,
    List.take_zero]

/-- Along $\mu \neq 0$, the boundary $f(\mu) = 0$ separating `[111...]` from `[110...]` is
precisely the secondary homoclinic locus. -/
theorem saddleFocusMap_mu_eq_zero_iff_isHomoclinicOrbit_two {μ ρ ω φ : ℝ} (hμ : μ ≠ 0) :
    saddleFocusMap μ ρ ω φ μ = 0 ↔ IsHomoclinicOrbit μ ρ ω φ 2 := by
  rw [isHomoclinicOrbit_two_iff]
  exact ⟨fun h ↦ ⟨hμ, h⟩, And.right⟩

/-- Dyadic parameter-space invariant $K(\rho, \mu) = \sum_{i=1}^L S_i / 2^i$ associated with the
horizon-$N$ excursion sequence `symbolicSequence μ ρ ω φ N`. -/
noncomputable def parameterCodeK (μ ρ ω φ : ℝ) (N : ℕ) : ℝ :=
  dyadicEmbedding (symbolicSequence μ ρ ω φ N)

theorem parameterCodeK_def :
    parameterCodeK = fun μ ρ ω φ N ↦ dyadicEmbedding (symbolicSequence μ ρ ω φ N) :=
  rfl

@[simp, grind =]
theorem parameterCodeK_apply (μ ρ ω φ : ℝ) (N : ℕ) :
    parameterCodeK μ ρ ω φ N = dyadicEmbedding (symbolicSequence μ ρ ω φ N) :=
  rfl

/-- The dyadic parameter code $K(\rho, \mu)$ always lies in the closed unit interval $[0, 1]$. -/
theorem parameterCodeK_mem_Icc (μ ρ ω φ : ℝ) (N : ℕ) :
    parameterCodeK μ ρ ω φ N ∈ Set.Icc 0 1 :=
  dyadicEmbedding_mem_Icc (symbolicSequence μ ρ ω φ N)

end SymbolicCoding

end Papers.arxiv_2307_14518
end
