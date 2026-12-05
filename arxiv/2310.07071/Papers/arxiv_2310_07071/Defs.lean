module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bairrington, "Bonded Trajectories
   of the $3x+\gamma$ Problem", arXiv:2310.07071 (v1), https://arxiv.org/abs/2310.07071.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import PaperLib.NumberTheory.Collatz.Basic
public import PaperLib.NumberTheory.Collatz.StoppingTime
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Sort

/-!
# Core Definitions for Bounded Trajectories of the $3x+\gamma$ Problem

This module formalizes the foundational dynamical, combinatorial, and matrix definitions for
`arXiv:2310.07071v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_07071.collatzInt`, `Papers.arxiv_2310_07071.compressedCollatzInt`:
  the classical Collatz and compressed $3x+1$ maps on $\mathbb{Z}$, bridged to `Nat.collatzStep`.
- `Papers.arxiv_2310_07071.compressedCharStep`,
  `Papers.arxiv_2310_07071.compressedCharPrefix`: the parity characteristic sequence of the
  compressed $3x+1$ map.
- `Papers.arxiv_2310_07071.collatzGamma`, `Papers.arxiv_2310_07071.chiStep`,
  `Papers.arxiv_2310_07071.charTraj`, `Papers.arxiv_2310_07071.trajectory`,
  `Papers.arxiv_2310_07071.charTrajectory`, `Papers.arxiv_2310_07071.IsAssociatedBinarySeq`:
  the $3x+\gamma$ step map $C_\gamma$, parity characteristic trajectory $\chi_\gamma^i(n)$, and
  associated binary sequences.
- `Papers.arxiv_2310_07071.StartsIntegralLoop`,
  `Papers.arxiv_2310_07071.StartsIntegralLoopOfLength`,
  `Papers.arxiv_2310_07071.integralLoopLength`,
  `Papers.arxiv_2310_07071.IsBoundedTrajectory`: integral loops, minimal loop lengths, and
  bounded trajectories.
- `Papers.arxiv_2310_07071.zeroCount`, `Papers.arxiv_2310_07071.oneCount`,
  `Papers.arxiv_2310_07071.oddIndex`, `Papers.arxiv_2310_07071.leadingZeros`,
  `Papers.arxiv_2310_07071.zeroGap`, `Papers.arxiv_2310_07071.loopGapVec`,
  `Papers.arxiv_2310_07071.integralLoopVec`: zero/one counts $\rho$ and $\nu$, odd-step
  indexing sequence $(i_j)_{j=0}^{\nu-1}$, zero-run lengths $m_0, \dots, m_\nu$, and the
  integral loop vector $[n]$.
- `Papers.arxiv_2310_07071.IntegralLoopVecEqual`,
  `Papers.arxiv_2310_07071.IntegralLoopVecSimilar`,
  `Papers.arxiv_2310_07071.IntegralLoopVecDistinct`: equality, cyclic similarity, and
  distinctness of integral loop vectors.
- `Papers.arxiv_2310_07071.cyclicPermMatrix`, `Papers.arxiv_2310_07071.diagTwoMatrix`,
  `Papers.arxiv_2310_07071.loopMatrixD`, `Papers.arxiv_2310_07071.threeVec`,
  `Papers.arxiv_2310_07071.onesVec`, `Papers.arxiv_2310_07071.loopMatrixM`,
  `Papers.arxiv_2310_07071.loopWeightZ`, `Papers.arxiv_2310_07071.loopMatrixR`: the matrices
  $\mathcal{P}$, $\mathcal{L}_n$, $\mathcal{D}_n$, $\mathcal{M}_n$, and $\mathcal{R}_n$, together
  with vectors $\overrightarrow{\mathfrak{3}}^\nu$, $\overrightarrow{\mathfrak{1}}^\nu$, and
  weighted geometric-mean entries $z_i$.

## Source correspondence

- `Thesis_wo_USTC.tex` (`arXiv:2310.07071v1`):
  - Section 1.3 unlabelled definitions (`L84-104`, `L140-152`): `collatzInt`,
    `compressedCollatzInt`, `compressedCharStep`, `compressedCharPrefix`.
  - `\label{C}` (`L713-726`): `collatzGamma`.
  - `\label{D}` (`L728-742`): `chiStep`, `charTraj`, `charTrajLiteral`.
  - `\label{A}` (`L744-747`), `\label{B}` (`L749-751`), `L763-766`: `trajectory`,
    `charTrajectory`, `IsBinarySeq`, `IsAssociatedBinarySeq`.
  - `\label{E}` (`L869-871`), `\label{F}` (`L873-875`), `L919-922`: `StartsIntegralLoop`,
    `StartsIntegralLoopOfLength`, `integralLoopLength`, `IsBoundedTrajectory`.
  - `\label{index_seq}` (`L932-934`), `\label{2B}` / `\label{int_loop_vec}` (`L936-942`),
    `\label{similar_v}` (`L978-985`): `oddIndex`, `integralLoopVec`, `IntegralLoopVecEqual`,
    `IntegralLoopVecSimilar`, `IntegralLoopVecDistinct`.
  - `\label{cal_p}` (`L1007-1017`), `\label{3A}` (`L1028-1035`),
    `\label{def_d_n}` / `\label{d_n}` (`L1037-1046`), `L1190-1197`, `\label{m_n}` (`L1209-1217`),
    `\label{z_i}` / `\label{z_def}` / `\label{r_n}` (`L2238-2250`): `cyclicPermMatrix`,
    `diagTwoMatrix`, `loopMatrixD`, `threeVec`, `onesVec`, `loopMatrixM`, `loopWeightZ`,
    `loopMatrixR`.

## Formalization notes

In `Thesis_wo_USTC.tex` (`arXiv:2310.07071v1`), Definition `\label{D}` (`L728-742`) defines
$\chi_\gamma(n)$ via the parity of $C_\gamma(n)$ and simultaneously writes
$\chi_\gamma^{k+1}(n) = \chi_\gamma \circ C_\gamma^{k+1}(n)$, shifting indices by one step for
$k \ge 0$ and omitting the parity of $C_\gamma^1(n)$. `charTraj` records the intended parity
$\chi_\gamma^i(n) = C_\gamma^i(n) \bmod 2$ (`\chi_\gamma \circ C_\gamma^k(n)` for $i = k + 1$),
while `charTrajLiteral` preserves the literal formula for the counterexample documented in
`Papers/arxiv_2310_07071/README.md` (`## Formalization Notes`).
-/

public section

open scoped BigOperators
open PaperLib

namespace Papers.arxiv_2310_07071

/-! ### Classical $3x+1$ Mappings on $\mathbb{Z}$ -/

/-- The classical Collatz mapping $C : \mathbb{Z} \to \mathbb{Z}$ sending odd integers $n$ to
$3n + 1$ and even integers $n$ to $n / 2$. -/
def collatzInt (n : ℤ) : ℤ :=
  if Odd n then 3 * n + 1 else n / 2

theorem collatzInt_def (n : ℤ) :
    collatzInt n = if Odd n then 3 * n + 1 else n / 2 := by rfl

@[simp, grind =]
theorem collatzInt_of_odd {n : ℤ} (hn : Odd n) : collatzInt n = 3 * n + 1 := by
  classical
  simp [collatzInt_def, hn]

@[simp, grind =]
theorem collatzInt_of_even {n : ℤ} (hn : Even n) : collatzInt n = n / 2 := by
  classical
  have hno : ¬ Odd n := Int.not_odd_iff_even.mpr hn
  simp [collatzInt_def, hno]

/-- The compressed $3x+1$ mapping $T : \mathbb{Z} \to \mathbb{Z}$ sending odd integers $n$ to
$(3n + 1) / 2$ and even integers $n$ to $n / 2$. -/
def compressedCollatzInt (n : ℤ) : ℤ :=
  if Odd n then (3 * n + 1) / 2 else n / 2

theorem compressedCollatzInt_def (n : ℤ) :
    compressedCollatzInt n = if Odd n then (3 * n + 1) / 2 else n / 2 := by rfl

@[simp, grind =]
theorem compressedCollatzInt_of_odd {n : ℤ} (hn : Odd n) :
    compressedCollatzInt n = (3 * n + 1) / 2 := by
  classical
  simp [compressedCollatzInt_def, hn]

@[simp, grind =]
theorem compressedCollatzInt_of_even {n : ℤ} (hn : Even n) :
    compressedCollatzInt n = n / 2 := by
  classical
  have hno : ¬ Odd n := Int.not_odd_iff_even.mpr hn
  simp [compressedCollatzInt_def, hno]

/-- Compatibility between `compressedCollatzInt` on nonnegative integers and `Nat.collatzStep`. -/
@[simp, grind =]
theorem compressedCollatzInt_natCast (n : ℕ) :
    compressedCollatzInt (n : ℤ) = (Nat.collatzStep n : ℤ) := by
  rcases Nat.even_or_odd n with hn | hn
  · have hni : Even (n : ℤ) := by obtain ⟨k, rfl⟩ := hn; exact ⟨(k : ℤ), by push_cast; ring⟩
    rw [compressedCollatzInt_of_even hni, Nat.collatzStep_of_even hn]
    omega
  · have hni : Odd (n : ℤ) := by obtain ⟨k, rfl⟩ := hn; exact ⟨(k : ℤ), by push_cast; ring⟩
    rw [compressedCollatzInt_of_odd hni, Nat.collatzStep_of_odd hn]
    omega

/-- The parity indicator $\chi_i(n) \in \{0, 1\}$ of the $i$-th iterate $T^i(n)$ of the
compressed $3x+1$ mapping. -/
def compressedCharStep (i : ℕ) (n : ℤ) : ℕ :=
  if Odd ((compressedCollatzInt)^[i] n) then 1 else 0

theorem compressedCharStep_def (i : ℕ) (n : ℤ) :
    compressedCharStep i n = if Odd ((compressedCollatzInt)^[i] n) then 1 else 0 := by rfl

@[simp, grind =]
theorem compressedCharStep_apply (i : ℕ) (n : ℤ) :
    compressedCharStep i n = (((compressedCollatzInt)^[i] n) % 2).toNat := by
  classical
  rw [compressedCharStep_def]
  rcases Int.even_or_odd ((compressedCollatzInt)^[i] n) with h | h
  · have hno : ¬ Odd ((compressedCollatzInt)^[i] n) := Int.not_odd_iff_even.mpr h
    rw [ite_eq_right_iff.mpr fun ho ↦ absurd ho hno]
    obtain ⟨k, hk⟩ := h
    rw [hk]
    omega
  · rw [ite_eq_left_iff.mpr fun hno ↦ absurd h hno]
    obtain ⟨k, hk⟩ := h
    rw [hk]
    omega

/-- The length-$N$ parity vector $(\chi_0(n), \dots, \chi_{N-1}(n))$ of the compressed $3x+1$
mapping. -/
def compressedCharPrefix (N : ℕ) (n : ℤ) : Fin N → ℕ :=
  fun i ↦ compressedCharStep i.val n

theorem compressedCharPrefix_def (N : ℕ) (n : ℤ) :
    compressedCharPrefix N n = fun i ↦ compressedCharStep i.val n := by rfl

@[simp, grind =]
theorem compressedCharPrefix_apply (N : ℕ) (n : ℤ) (i : Fin N) :
    compressedCharPrefix N n i = compressedCharStep i.val n := by rfl

/-! ### Generalized $3x+\gamma$ Mapping and Trajectories -/

/-- The generalized Collatz mapping $C_\gamma : \mathbb{N} \to \mathbb{N}$, defined on positive
integers by $C_\gamma(n) = 3n + \gamma$ when $n$ is odd and $C_\gamma(n) = n / 2$ when $n$ is
even. -/
def collatzGamma (γ n : ℕ) : ℕ :=
  if Odd n then 3 * n + γ else n / 2

theorem collatzGamma_def (γ n : ℕ) :
    collatzGamma γ n = if Odd n then 3 * n + γ else n / 2 := by rfl

@[simp, grind =]
theorem collatzGamma_of_odd (γ : ℕ) {n : ℕ} (hn : Odd n) :
    collatzGamma γ n = 3 * n + γ := by
  classical
  simp [collatzGamma_def, hn]

@[simp, grind =]
theorem collatzGamma_of_even (γ : ℕ) {n : ℕ} (hn : Even n) :
    collatzGamma γ n = n / 2 := by
  classical
  have hno : ¬ Odd n := Nat.not_odd_iff_even.mpr hn
  simp [collatzGamma_def, hno]

/-- For positive $n$, $C_\gamma(n)$ is strictly positive. -/
theorem collatzGamma_pos {γ n : ℕ} (hn : 0 < n) : 0 < collatzGamma γ n := by
  rcases Nat.even_or_odd n with h | h
  · rw [collatzGamma_of_even γ h]
    obtain ⟨k, rfl⟩ := h
    omega
  · rw [collatzGamma_of_odd γ h]
    omega

/-- Every iterate $C_\gamma^k(n)$ of a positive integer $n$ remains strictly positive. -/
theorem collatzGamma_iterate_pos {γ n : ℕ} (hn : 0 < n) (k : ℕ) :
    0 < (collatzGamma γ)^[k] n := by
  induction k with
  | zero => simpa using hn
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact collatzGamma_pos ih

/-- Compatibility between `collatzGamma 1` and `collatzInt`. -/
theorem collatzGamma_one_natCast (n : ℕ) :
    (collatzGamma 1 n : ℤ) = collatzInt (n : ℤ) := by
  rcases Nat.even_or_odd n with hn | hn
  · have hni : Even (n : ℤ) := by obtain ⟨k, rfl⟩ := hn; exact ⟨(k : ℤ), by push_cast; ring⟩
    rw [collatzGamma_of_even 1 hn, collatzInt_of_even hni]
    omega
  · have hni : Odd (n : ℤ) := by obtain ⟨k, rfl⟩ := hn; exact ⟨(k : ℤ), by push_cast; ring⟩
    rw [collatzGamma_of_odd 1 hn, collatzInt_of_odd hni]
    push_cast
    ring

/-- The single-step characteristic map $\chi_\gamma(n) \in \{0, 1\}$ recording the parity of
$C_\gamma(n)$. -/
def chiStep (γ n : ℕ) : ℕ :=
  collatzGamma γ n % 2

theorem chiStep_def (γ n : ℕ) : chiStep γ n = collatzGamma γ n % 2 := by rfl

@[simp, grind =]
theorem chiStep_apply (γ n : ℕ) : chiStep γ n = collatzGamma γ n % 2 := by rfl

/-- The $i$-th term $\chi_\gamma^i(n) = C_\gamma^i(n) \bmod 2 \in \{0, 1\}$ of the
characteristic trajectory of $n$, satisfying $\chi_\gamma^0(n) = n \bmod 2$ and
$\chi_\gamma^{k+1}(n) = \chi_\gamma(C_\gamma^k(n))$. -/
def charTraj (γ n i : ℕ) : ℕ :=
  (collatzGamma γ)^[i] n % 2

theorem charTraj_def (γ n i : ℕ) : charTraj γ n i = (collatzGamma γ)^[i] n % 2 := by rfl

@[simp, grind =]
theorem charTraj_zero (γ n : ℕ) : charTraj γ n 0 = n % 2 := by rfl

@[simp, grind =]
theorem charTraj_succ (γ n k : ℕ) :
    charTraj γ n (k + 1) = chiStep γ ((collatzGamma γ)^[k] n) := by
  rw [charTraj_def, chiStep_def, Function.iterate_succ_apply']

theorem charTraj_eq_one_iff (γ n i : ℕ) :
    charTraj γ n i = 1 ↔ Odd ((collatzGamma γ)^[i] n) := by
  rw [charTraj_def, Nat.odd_iff]

theorem charTraj_eq_zero_iff (γ n i : ℕ) :
    charTraj γ n i = 0 ↔ Even ((collatzGamma γ)^[i] n) := by
  rw [charTraj_def, Nat.even_iff]

theorem charTraj_zero_or_one (γ n i : ℕ) :
    charTraj γ n i = 0 ∨ charTraj γ n i = 1 := by
  rw [charTraj_def]
  omega

/-- The unshifted literal recurrence from Definition `\label{D}` (`L740`), setting step $0$ to
$n \bmod 2$ and step $k + 1$ to $\chi_\gamma(C_\gamma^{k+1}(n))$, retained to witness the
off-by-one discrepancy documented in `Papers/arxiv_2310_07071/README.md`
(`## Formalization Notes`). -/
def charTrajLiteral (γ n i : ℕ) : ℕ :=
  if i = 0 then n % 2 else chiStep γ ((collatzGamma γ)^[i] n)

theorem charTrajLiteral_def (γ n i : ℕ) :
    charTrajLiteral γ n i = if i = 0 then n % 2 else chiStep γ ((collatzGamma γ)^[i] n) := by rfl

@[simp, grind =]
theorem charTrajLiteral_zero (γ n : ℕ) : charTrajLiteral γ n 0 = n % 2 := by rfl

@[simp, grind =]
theorem charTrajLiteral_succ (γ n k : ℕ) :
    charTrajLiteral γ n (k + 1) = chiStep γ ((collatzGamma γ)^[k + 1] n) := by rfl

/-- The trajectory $(C_\gamma^k(n))_{k \ge 0}$ of $n$ under $C_\gamma$. -/
def trajectory (γ n : ℕ) : ℕ → ℕ :=
  fun k ↦ (collatzGamma γ)^[k] n

theorem trajectory_def (γ n : ℕ) : trajectory γ n = fun k ↦ (collatzGamma γ)^[k] n := by rfl

@[simp, grind =]
theorem trajectory_apply (γ n k : ℕ) : trajectory γ n k = (collatzGamma γ)^[k] n := by rfl

/-- The characteristic trajectory $(\chi_\gamma^k(n))_{k \ge 0}$ of $n$. -/
def charTrajectory (γ n : ℕ) : ℕ → ℕ :=
  fun k ↦ charTraj γ n k

theorem charTrajectory_def (γ n : ℕ) : charTrajectory γ n = fun k ↦ charTraj γ n k := by rfl

@[simp, grind =]
theorem charTrajectory_apply (γ n k : ℕ) : charTrajectory γ n k = charTraj γ n k := by rfl

/-- Predicate characterizing infinite sequences valued in $\{0, 1\}$. -/
def IsBinarySeq (B : ℕ → ℕ) : Prop :=
  ∀ i : ℕ, B i = 0 ∨ B i = 1

@[simp, grind =]
theorem isBinarySeq_iff (B : ℕ → ℕ) :
    IsBinarySeq B ↔ ∀ i : ℕ, B i = 0 ∨ B i = 1 := by rfl

/-- A binary sequence $B$ is associated to the characteristic trajectory of $n$ when
$B_i = \chi_\gamma^i(n)$ for all $i \ge 0$. -/
def IsAssociatedBinarySeq (γ n : ℕ) (B : ℕ → ℕ) : Prop :=
  B = charTrajectory γ n

@[simp, grind =]
theorem isAssociatedBinarySeq_iff (γ n : ℕ) (B : ℕ → ℕ) :
    IsAssociatedBinarySeq γ n B ↔ B = charTrajectory γ n := by rfl

theorem isBinarySeq_charTrajectory (γ n : ℕ) : IsBinarySeq (charTrajectory γ n) := by
  rw [isBinarySeq_iff]
  intro i
  rw [charTrajectory_apply]
  exact charTraj_zero_or_one γ n i

/-! ### Integral Loops and Bounded Trajectories -/

/-- An integer $n$ starts an integral loop for $C_\gamma$ if $C_\gamma^N(n) = n$ for some
$N > 0$. -/
def StartsIntegralLoop (γ n : ℕ) : Prop :=
  ∃ N : ℕ, 0 < N ∧ (collatzGamma γ)^[N] n = n

@[simp, grind =]
theorem startsIntegralLoop_iff (γ n : ℕ) :
    StartsIntegralLoop γ n ↔ ∃ N : ℕ, 0 < N ∧ (collatzGamma γ)^[N] n = n := by rfl

/-- An integer $n$ starts an integral loop of minimal positive length $N$ for $C_\gamma$. -/
def StartsIntegralLoopOfLength (γ n N : ℕ) : Prop :=
  0 < N ∧ (collatzGamma γ)^[N] n = n ∧
    ∀ i : ℕ, 0 < i → i < N → (collatzGamma γ)^[i] n ≠ n

@[simp, grind =]
theorem startsIntegralLoopOfLength_iff (γ n N : ℕ) :
    StartsIntegralLoopOfLength γ n N ↔
      0 < N ∧ (collatzGamma γ)^[N] n = n ∧
        ∀ i : ℕ, 0 < i → i < N → (collatzGamma γ)^[i] n ≠ n := by rfl

/-- The minimal positive period $N = \min \{i > 0 \mid C_\gamma^i(n) = n\}$ of an integral loop
starting at $n$. -/
noncomputable def integralLoopLength {γ n : ℕ} (h : StartsIntegralLoop γ n) : ℕ := by
  classical
  exact Nat.find (startsIntegralLoop_iff γ n |>.mp h)

theorem startsIntegralLoopOfLength_integralLoopLength {γ n : ℕ} (h : StartsIntegralLoop γ n) :
    StartsIntegralLoopOfLength γ n (integralLoopLength h) := by
  classical
  have hex : ∃ N : ℕ, 0 < N ∧ (collatzGamma γ)^[N] n = n := (startsIntegralLoop_iff γ n).mp h
  have hspec := Nat.find_spec hex
  rw [startsIntegralLoopOfLength_iff]
  refine ⟨hspec.1, hspec.2, fun i hi hlt heq ↦ ?_⟩
  exact Nat.find_min hex hlt ⟨hi, heq⟩

theorem startsIntegralLoop_of_length {γ n N : ℕ} (h : StartsIntegralLoopOfLength γ n N) :
    StartsIntegralLoop γ n := by
  rw [startsIntegralLoopOfLength_iff] at h
  rw [startsIntegralLoop_iff]
  exact ⟨N, h.1, h.2.1⟩

/-- The trajectory of $n$ under $C_\gamma$ is bounded if there exists $\Omega > 0$ strictly
bounding $\sup_{i > 0} C_\gamma^i(n)$. -/
def IsBoundedTrajectory (γ n : ℕ) : Prop :=
  ∃ Ω : ℕ, 0 < Ω ∧ ∀ i : ℕ, 0 < i → (collatzGamma γ)^[i] n < Ω

@[simp, grind =]
theorem isBoundedTrajectory_iff (γ n : ℕ) :
    IsBoundedTrajectory γ n ↔
      ∃ Ω : ℕ, 0 < Ω ∧ ∀ i : ℕ, 0 < i → (collatzGamma γ)^[i] n < Ω := by rfl

/-! ### Counts $\rho, \nu$, Indexing Sequence $(i_j)$, Zero-Gaps $m_j$, and $[n]$ -/

/-- The finite set of indices $0 \le i < \mathrm{len}$ at which $\chi_\gamma^i(n) = 0$. -/
def zeroIndicesFinset (γ n len : ℕ) : Finset ℕ :=
  (Finset.range len).filter (fun i ↦ charTraj γ n i = 0)

theorem zeroIndicesFinset_def (γ n len : ℕ) :
    zeroIndicesFinset γ n len = (Finset.range len).filter (fun i ↦ charTraj γ n i = 0) := by rfl

theorem mem_zeroIndicesFinset {γ n len i : ℕ} :
    i ∈ zeroIndicesFinset γ n len ↔ i < len ∧ charTraj γ n i = 0 := by
  simp [zeroIndicesFinset_def]

/-- The finite set of indices $0 \le i < \mathrm{len}$ at which $\chi_\gamma^i(n) = 1$. -/
def oneIndicesFinset (γ n len : ℕ) : Finset ℕ :=
  (Finset.range len).filter (fun i ↦ charTraj γ n i = 1)

theorem oneIndicesFinset_def (γ n len : ℕ) :
    oneIndicesFinset γ n len = (Finset.range len).filter (fun i ↦ charTraj γ n i = 1) := by rfl

theorem mem_oneIndicesFinset {γ n len i : ℕ} :
    i ∈ oneIndicesFinset γ n len ↔ i < len ∧ charTraj γ n i = 1 := by
  simp [oneIndicesFinset_def]

/-- The count $\rho$ of zeros in $(\chi_\gamma^i(n))_{0 \le i < \mathrm{len}}$. -/
def zeroCount (γ n len : ℕ) : ℕ :=
  (zeroIndicesFinset γ n len).card

theorem zeroCount_def (γ n len : ℕ) :
    zeroCount γ n len = (zeroIndicesFinset γ n len).card := by rfl

/-- The count $\nu$ of ones in $(\chi_\gamma^i(n))_{0 \le i < \mathrm{len}}$. -/
def oneCount (γ n len : ℕ) : ℕ :=
  (oneIndicesFinset γ n len).card

theorem oneCount_def (γ n len : ℕ) :
    oneCount γ n len = (oneIndicesFinset γ n len).card := by rfl

/-- Partition identity $\rho + \nu = \mathrm{len}$ on any finite prefix of length `len`. -/
@[simp, grind =]
theorem zeroCount_add_oneCount (γ n len : ℕ) :
    zeroCount γ n len + oneCount γ n len = len := by
  rw [zeroCount_def, oneCount_def, zeroIndicesFinset_def, oneIndicesFinset_def]
  have hcomp :
      (Finset.range len).filter (fun i ↦ charTraj γ n i = 1) =
        (Finset.range len).filter (fun i ↦ ¬ charTraj γ n i = 0) := by
    ext i
    rcases charTraj_zero_or_one γ n i with h | h <;> simp [h]
  rw [hcomp, Finset.card_filter_add_card_filter_not, Finset.card_range]

/-- The strictly increasing indexing sequence $(i_j)_{j=0}^{\nu-1}$ of odd-iterate positions
in $\{0, \dots, \mathrm{len} - 1\}$. -/
def oddIndex (γ n len : ℕ) (j : Fin (oneCount γ n len)) : ℕ :=
  (oneIndicesFinset γ n len).orderEmbOfFin (oneCount_def γ n len).symm j

theorem oddIndex_def (γ n len : ℕ) (j : Fin (oneCount γ n len)) :
    oddIndex γ n len j =
      (oneIndicesFinset γ n len).orderEmbOfFin (oneCount_def γ n len).symm j := by rfl

theorem oddIndex_strictMono (γ n len : ℕ) : StrictMono (oddIndex γ n len) := by
  intro a b hab
  rw [oddIndex_def, oddIndex_def]
  exact ((oneIndicesFinset γ n len).orderEmbOfFin (oneCount_def γ n len).symm).strictMono hab

theorem oddIndex_lt_len (γ n len : ℕ) (j : Fin (oneCount γ n len)) :
    oddIndex γ n len j < len := by
  rw [oddIndex_def]
  exact (mem_oneIndicesFinset.mp <|
    Finset.orderEmbOfFin_mem (oneIndicesFinset γ n len) (oneCount_def γ n len).symm j).1

@[simp, grind =]
theorem charTraj_oddIndex (γ n len : ℕ) (j : Fin (oneCount γ n len)) :
    charTraj γ n (oddIndex γ n len j) = 1 := by
  rw [oddIndex_def]
  exact (mem_oneIndicesFinset.mp <|
    Finset.orderEmbOfFin_mem (oneIndicesFinset γ n len) (oneCount_def γ n len).symm j).2

theorem odd_iterate_oddIndex (γ n len : ℕ) (j : Fin (oneCount γ n len)) :
    Odd ((collatzGamma γ)^[oddIndex γ n len j] n) :=
  (charTraj_eq_one_iff γ n _).mp (charTraj_oddIndex γ n len j)

/-- Count $m_0$ of leading zeros in $(\chi_\gamma^i(n))_{0 \le i < \mathrm{len}}$ prior to the
first odd term. -/
def leadingZeros (γ n len : ℕ) : ℕ :=
  ((Finset.range len).filter (fun i ↦ ∀ k ≤ i, charTraj γ n k = 0)).card

theorem leadingZeros_def (γ n len : ℕ) :
    leadingZeros γ n len =
      ((Finset.range len).filter (fun i ↦ ∀ k ≤ i, charTraj γ n k = 0)).card := by rfl

/-- Zero-run lengths $m_j$ in $(\chi_\gamma^i(n))_{0 \le i < \mathrm{len}}$: $m_0$ is the count
of leading zeros, $m_j$ ($1 \le j \le \nu - 1$) is the count of zeros strictly between
$i_{j-1}$ and $i_j$, and $m_\nu$ is the count of remaining zeros after $i_{\nu-1}$. -/
def zeroGap (γ n len j : ℕ) : ℕ :=
  if j = 0 then
    leadingZeros γ n len
  else if hj : j < oneCount γ n len then
    ((Finset.Ioo (oddIndex γ n len ⟨j - 1, by omega⟩) (oddIndex γ n len ⟨j, hj⟩)).filter
      (fun i ↦ charTraj γ n i = 0)).card
  else if hj_eq : j = oneCount γ n len ∧ 0 < oneCount γ n len then
    ((Finset.Ico (oddIndex γ n len ⟨j - 1, by omega⟩ + 1) len).filter
      (fun i ↦ charTraj γ n i = 0)).card
  else
    0

theorem zeroGap_def (γ n len j : ℕ) :
    zeroGap γ n len j =
      if j = 0 then
        leadingZeros γ n len
      else if hj : j < oneCount γ n len then
        ((Finset.Ioo (oddIndex γ n len ⟨j - 1, by omega⟩) (oddIndex γ n len ⟨j, hj⟩)).filter
          (fun i ↦ charTraj γ n i = 0)).card
      else if hj_eq : j = oneCount γ n len ∧ 0 < oneCount γ n len then
        ((Finset.Ico (oddIndex γ n len ⟨j - 1, by omega⟩ + 1) len).filter
          (fun i ↦ charTraj γ n i = 0)).card
      else
        0 := by rfl

@[simp, grind =]
theorem zeroGap_zero (γ n len : ℕ) : zeroGap γ n len 0 = leadingZeros γ n len := by rfl

/-- Zero-indexed vector $(m_1, \dots, m_\nu)$ of the $\nu$ post-odd zero-run lengths. -/
def loopGapVec (γ n len : ℕ) (j : Fin (oneCount γ n len)) : ℕ :=
  zeroGap γ n len (j.val + 1)

theorem loopGapVec_def (γ n len : ℕ) :
    loopGapVec γ n len = fun j ↦ zeroGap γ n len (j.val + 1) := by rfl

@[simp, grind =]
theorem loopGapVec_apply (γ n len : ℕ) (j : Fin (oneCount γ n len)) :
    loopGapVec γ n len j = zeroGap γ n len (j.val + 1) := by rfl

/-- The integral loop vector $[n] \in \mathbb{Z}^\nu$ whose $j$-th entry is the odd iterate
$C_\gamma^{i_j}(n)$. -/
def integralLoopVec (γ n N : ℕ) (j : Fin (oneCount γ n N)) : ℤ :=
  ((collatzGamma γ)^[oddIndex γ n N j] n : ℤ)

theorem integralLoopVec_def (γ n N : ℕ) :
    integralLoopVec γ n N =
      fun j : Fin (oneCount γ n N) ↦ ((collatzGamma γ)^[oddIndex γ n N j] n : ℤ) := by rfl

@[simp, grind =]
theorem integralLoopVec_apply (γ n N : ℕ) (j : Fin (oneCount γ n N)) :
    integralLoopVec γ n N j = ((collatzGamma γ)^[oddIndex γ n N j] n : ℤ) := by rfl

/-- Equality of two integral loop vectors $[n]$ and $[\tilde{n}]$ of common dimension $\nu$. -/
def IntegralLoopVecEqual (γ n n' N : ℕ) (hν : oneCount γ n N = oneCount γ n' N) : Prop :=
  ∀ j : Fin (oneCount γ n N),
    integralLoopVec γ n N j = integralLoopVec γ n' N (j.cast hν)

@[simp, grind =]
theorem integralLoopVecEqual_iff (γ n n' N : ℕ) (hν : oneCount γ n N = oneCount γ n' N) :
    IntegralLoopVecEqual γ n n' N hν ↔
      ∀ j : Fin (oneCount γ n N),
        integralLoopVec γ n N j = integralLoopVec γ n' N (j.cast hν) := by rfl

/-- Similarity $[n] \approx [\tilde{n}]$ of two integral loop vectors via a nontrivial cyclic
shift $0 < k \le \nu - 1$. -/
def IntegralLoopVecSimilar (γ n n' N : ℕ) (hν : oneCount γ n N = oneCount γ n' N) : Prop :=
  ∃ k : ℕ, 0 < k ∧ k < oneCount γ n N ∧
    ∀ j : Fin (oneCount γ n N),
      integralLoopVec γ n N ⟨(j.val + k) % oneCount γ n N, Nat.mod_lt _ (Fin.pos j)⟩ =
        integralLoopVec γ n' N (j.cast hν)

@[simp, grind =]
theorem integralLoopVecSimilar_iff (γ n n' N : ℕ) (hν : oneCount γ n N = oneCount γ n' N) :
    IntegralLoopVecSimilar γ n n' N hν ↔
      ∃ k : ℕ, 0 < k ∧ k < oneCount γ n N ∧
        ∀ j : Fin (oneCount γ n N),
          integralLoopVec γ n N ⟨(j.val + k) % oneCount γ n N, Nat.mod_lt _ (Fin.pos j)⟩ =
            integralLoopVec γ n' N (j.cast hν) := by rfl

/-- Two integral loop vectors of common dimension $\nu$ are distinct if they are neither equal
nor cyclically similar. -/
def IntegralLoopVecDistinct (γ n n' N : ℕ) (hν : oneCount γ n N = oneCount γ n' N) : Prop :=
  ¬ IntegralLoopVecEqual γ n n' N hν ∧ ¬ IntegralLoopVecSimilar γ n n' N hν

@[simp, grind =]
theorem integralLoopVecDistinct_iff (γ n n' N : ℕ) (hν : oneCount γ n N = oneCount γ n' N) :
    IntegralLoopVecDistinct γ n n' N hν ↔
      ¬ IntegralLoopVecEqual γ n n' N hν ∧ ¬ IntegralLoopVecSimilar γ n n' N hν := by rfl

/-! ### Matrices $\mathcal{P}, \mathcal{L}_n, \mathcal{D}_n, \mathcal{M}_n, \mathcal{R}_n$ -/

/-- The $\nu \times \nu$ cyclic shift permutation matrix
$\mathcal{P} = \sum_{j=1}^\nu e_{j, |j|_\nu + 1}$. -/
def cyclicPermMatrix (ν : ℕ) (R : Type*) [Zero R] [One R] : Matrix (Fin ν) (Fin ν) R :=
  Matrix.of fun i j ↦ if (i.val + 1) % ν = j.val then 1 else 0

theorem cyclicPermMatrix_def (ν : ℕ) (R : Type*) [Zero R] [One R] :
    cyclicPermMatrix ν R = Matrix.of fun i j ↦ if (i.val + 1) % ν = j.val then 1 else 0 := by rfl

@[simp, grind =]
theorem cyclicPermMatrix_apply {ν : ℕ} {R : Type*} [Zero R] [One R] (i j : Fin ν) :
    cyclicPermMatrix ν R i j = if (i.val + 1) % ν = j.val then 1 else 0 := by rfl

/-- The diagonal matrix $\mathcal{L}_n = \mathrm{diag}(2^{m_1}, \dots, 2^{m_\nu})$. -/
def diagTwoMatrix (γ n N : ℕ) :
    Matrix (Fin (oneCount γ n N)) (Fin (oneCount γ n N)) ℤ :=
  Matrix.diagonal fun j ↦ (2 : ℤ) ^ loopGapVec γ n N j

theorem diagTwoMatrix_def (γ n N : ℕ) :
    diagTwoMatrix γ n N = Matrix.diagonal fun j ↦ (2 : ℤ) ^ loopGapVec γ n N j := by rfl

@[simp, grind =]
theorem diagTwoMatrix_apply (γ n N : ℕ) (i j : Fin (oneCount γ n N)) :
    diagTwoMatrix γ n N i j = if i = j then (2 : ℤ) ^ loopGapVec γ n N i else 0 := by
  simp [diagTwoMatrix_def, Matrix.diagonal_apply]

/-- The monomial shift matrix $\mathcal{D}_n = \mathcal{L}_n \mathcal{P}$. -/
def loopMatrixD (γ n N : ℕ) :
    Matrix (Fin (oneCount γ n N)) (Fin (oneCount γ n N)) ℤ :=
  diagTwoMatrix γ n N * cyclicPermMatrix (oneCount γ n N) ℤ

theorem loopMatrixD_def (γ n N : ℕ) :
    loopMatrixD γ n N = diagTwoMatrix γ n N * cyclicPermMatrix (oneCount γ n N) ℤ := by rfl

@[simp, grind =]
theorem loopMatrixD_apply (γ n N : ℕ) (i j : Fin (oneCount γ n N)) :
    loopMatrixD γ n N i j =
      if (i.val + 1) % oneCount γ n N = j.val then (2 : ℤ) ^ loopGapVec γ n N i else 0 := by
  rw [loopMatrixD_def, diagTwoMatrix_def, Matrix.diagonal_mul]
  simp [cyclicPermMatrix_apply]

/-- The vector $\overrightarrow{\mathfrak{3}}^\nu = (3^{\nu-1}, 3^{\nu-2}, \dots, 1)^T$. -/
def threeVec (ν : ℕ) : Fin ν → ℤ :=
  fun j ↦ (3 : ℤ) ^ (ν - 1 - j.val)

theorem threeVec_def (ν : ℕ) : threeVec ν = fun j ↦ (3 : ℤ) ^ (ν - 1 - j.val) := by rfl

@[simp, grind =]
theorem threeVec_apply (ν : ℕ) (j : Fin ν) :
    threeVec ν j = (3 : ℤ) ^ (ν - 1 - j.val) := by rfl

/-- The all-ones vector $\overrightarrow{\mathfrak{1}}^\nu = (1, \dots, 1)^T$. -/
def onesVec (ν : ℕ) (R : Type*) [One R] : Fin ν → R :=
  fun _ ↦ 1

theorem onesVec_def (ν : ℕ) (R : Type*) [One R] : onesVec ν R = fun _ ↦ 1 := by rfl

@[simp, grind =]
theorem onesVec_apply (ν : ℕ) (R : Type*) [One R] (j : Fin ν) : onesVec ν R j = 1 := by rfl

/-- The sequential-product matrix
$\mathcal{M}_n = \sum_{k=1}^\nu \mathcal{D}_n^{k-1} \sum_{j=1}^\nu e_{j,k}$. -/
def loopMatrixM (γ n N : ℕ) :
    Matrix (Fin (oneCount γ n N)) (Fin (oneCount γ n N)) ℤ :=
  ∑ k : Fin (oneCount γ n N),
    (loopMatrixD γ n N) ^ (k : ℕ) *
      Matrix.of (fun _ j : Fin (oneCount γ n N) ↦ if j = k then 1 else 0)

theorem loopMatrixM_def (γ n N : ℕ) :
    loopMatrixM γ n N =
      ∑ k : Fin (oneCount γ n N),
        (loopMatrixD γ n N) ^ (k : ℕ) *
          Matrix.of (fun _ j : Fin (oneCount γ n N) ↦ if j = k then 1 else 0) := by rfl

/-- The weighted geometric-mean parameters
$z_i = 2^{\frac{1}{\nu} \sum_{k=1}^{\nu-1} k \, m_{|i+k-2|_\nu + 1}}$ associated to an integral
loop. -/
noncomputable def loopWeightZ (γ n N : ℕ) (i : Fin (oneCount γ n N)) : ℝ :=
  Real.rpow 2
    ((∑ k ∈ Finset.Ico 1 (oneCount γ n N),
        (k : ℝ) * (loopGapVec γ n N ⟨(i.val + k - 1) % oneCount γ n N,
          Nat.mod_lt _ (Fin.pos i)⟩ : ℝ)) /
      (oneCount γ n N : ℝ))

theorem loopWeightZ_def (γ n N : ℕ) (i : Fin (oneCount γ n N)) :
    loopWeightZ γ n N i =
      Real.rpow 2
        ((∑ k ∈ Finset.Ico 1 (oneCount γ n N),
            (k : ℝ) * (loopGapVec γ n N ⟨(i.val + k - 1) % oneCount γ n N,
              Nat.mod_lt _ (Fin.pos i)⟩ : ℝ)) /
          (oneCount γ n N : ℝ)) := by rfl

/-- The row-circulant matrix $\mathcal{R}_n = \mathcal{R}(z_1, \dots, z_\nu)$ built from
`loopWeightZ` on the canonical `Matrix.rowCirculant` carrier. -/
noncomputable def loopMatrixR (γ n N : ℕ) :
    Matrix (Fin (oneCount γ n N)) (Fin (oneCount γ n N)) ℝ :=
  Matrix.rowCirculant (loopWeightZ γ n N)

theorem loopMatrixR_def (γ n N : ℕ) :
    loopMatrixR γ n N = Matrix.rowCirculant (loopWeightZ γ n N) := by rfl

@[simp, grind =]
theorem loopMatrixR_apply (γ n N : ℕ) (i j : Fin (oneCount γ n N)) :
    loopMatrixR γ n N i j = loopWeightZ γ n N (j - i) := by rfl

/-! ### Canonical Upstream Bridges (`Nat.collatzClassicStep`, `Nat.CollatzConjecture`,
  `Matrix.rowCirculant`) -/

/-- Compatibility between `collatzGamma 1` and `Nat.collatzClassicStep`. -/
@[simp, grind =]
theorem collatzGamma_one_eq_collatzClassicStep (n : ℕ) :
    collatzGamma 1 n = Nat.collatzClassicStep n := by
  rcases Nat.even_or_odd n with hn | hn
  · rw [collatzGamma_of_even 1 hn, Nat.collatzClassicStep_of_even hn]
  · rw [collatzGamma_of_odd 1 hn, Nat.collatzClassicStep_of_odd hn]

/-- Compatibility between iterates of `collatzGamma 1` and `Nat.collatzClassicStep`. -/
theorem collatzGamma_one_iterate_eq_collatzClassicStep (n k : ℕ) :
    (collatzGamma 1)^[k] n = Nat.collatzClassicStep^[k] n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      collatzGamma_one_eq_collatzClassicStep, ih]

/-- Compatibility between `collatzInt` on nonnegative integers and `Nat.collatzClassicStep`. -/
@[simp, grind =]
theorem collatzInt_natCast (n : ℕ) :
    collatzInt (n : ℤ) = (Nat.collatzClassicStep n : ℤ) := by
  rw [← collatzGamma_one_natCast, collatzGamma_one_eq_collatzClassicStep]

private theorem compressedCollatzInt_iterate_natCast (n k : ℕ) :
    (compressedCollatzInt)^[k] (n : ℤ) = (Nat.collatzStep^[k] n : ℤ) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      compressedCollatzInt_natCast, ih]

private theorem collatzInt_iterate_natCast (n k : ℕ) :
    (collatzInt)^[k] (n : ℤ) = (Nat.collatzClassicStep^[k] n : ℤ) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      collatzInt_natCast, ih]

/-- Equivalence between `Nat.CollatzConjecture` and termination of `compressedCollatzInt`
on positive integers (`Thesis_wo_USTC.tex`, Section 1.3). -/
theorem collatzConjecture_iff_compressedCollatzInt :
    Nat.CollatzConjecture ↔
      ∀ n : ℤ, 0 < n → ∃ k : ℕ, 0 < k ∧ (compressedCollatzInt)^[k] n = 1 := by
  rw [Nat.collatzConjecture_iff]
  refine ⟨fun h n hn ↦ ?_, fun h n₀ hn₀ ↦ ?_⟩
  · obtain ⟨k, hk, h1⟩ := h n.toNat (by omega)
    refine ⟨k, hk, ?_⟩
    rw [show n = (n.toNat : ℤ) by omega, compressedCollatzInt_iterate_natCast, h1]
    rfl
  · obtain ⟨k, hk, h1⟩ := h (n₀ : ℤ) (by omega)
    refine ⟨k, hk, ?_⟩
    rw [compressedCollatzInt_iterate_natCast] at h1
    exact_mod_cast h1

/-- Equivalence between `Nat.CollatzConjecture` and termination of `collatzInt`
on positive integers (`Thesis_wo_USTC.tex`, Section 1.3). -/
theorem collatzConjecture_iff_collatzInt :
    Nat.CollatzConjecture ↔
      ∀ n : ℤ, 0 < n → ∃ k : ℕ, 0 < k ∧ (collatzInt)^[k] n = 1 := by
  rw [Nat.collatzConjecture_iff_classic]
  refine ⟨fun h n hn ↦ ?_, fun h n₀ hn₀ ↦ ?_⟩
  · by_cases hn1 : n = 1
    · subst hn1
      refine ⟨3, by decide, ?_⟩
      change (collatzInt)^[3] ((1 : ℕ) : ℤ) = ((1 : ℕ) : ℤ)
      rw [collatzInt_iterate_natCast]
      rfl
    · obtain ⟨k, h1⟩ := h n.toNat (by omega)
      have hk_pos : 0 < k := by
        by_contra hk0
        rw [show k = 0 by omega, Function.iterate_zero_apply] at h1
        omega
      refine ⟨k, hk_pos, ?_⟩
      rw [show n = (n.toNat : ℤ) by omega, collatzInt_iterate_natCast, h1]
      rfl
  · obtain ⟨k, _, h1⟩ := h (n₀ : ℤ) (by omega)
    refine ⟨k, ?_⟩
    rw [collatzInt_iterate_natCast] at h1
    exact_mod_cast h1

/-- Bridge identifying `cyclicPermMatrix ν R` with `Matrix.rowCirculant` at `Pi.single 1 1`
for `1 < ν`. -/
theorem cyclicPermMatrix_eq_rowCirculant {ν : ℕ} (hν : 1 < ν) (R : Type*) [Zero R] [One R] :
    cyclicPermMatrix ν R = Matrix.rowCirculant (Pi.single ⟨1, hν⟩ (1 : R)) := by
  ext i j
  rw [cyclicPermMatrix_apply, Matrix.rowCirculant_apply, Pi.single_apply]
  have : NeZero ν := ⟨by omega⟩
  have heq : ((i.val + 1) % ν = j.val) ↔ j - i = ⟨1, hν⟩ := by
    rw [iff_comm, sub_eq_iff_eq_add, Fin.ext_iff, Fin.val_add]
    simp only [Nat.add_comm 1 i.val, eq_comm]
  simp only [heq]

end Papers.arxiv_2310_07071
