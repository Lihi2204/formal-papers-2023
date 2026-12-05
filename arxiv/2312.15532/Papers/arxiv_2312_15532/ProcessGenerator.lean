module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Casini, Rouven Frassek, Cristian
   Giardinà, "Duality for the multispecies stirring process with open boundaries",
   arXiv:2312.15532 (v1), https://arxiv.org/abs/2312.15532. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.Data.Fintype.Pi
public import PaperLib.Probability.MarkovProcess.MatrixUniformization
import Mathlib.Data.Nat.Choose.Sum

/-!
# Multispecies Stirring Process State Space and Generator

Formalizes Sections 2.1–2.2 of Francesco Casini, Rouven Frassek, and Cristian Giardinà,
*Duality for the multispecies stirring process with open boundaries* (`arXiv:2312.15532v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_15532.SiteOccupation`: single-site occupation vectors
  $n^x = (n_1^x, \dots, n_N^x) \in \mathbb{N}_0^N$ satisfying $\sum_{A=1}^N n_A^x = \nu$.
- `Papers.arxiv_2312_15532.StirringConfig`: graph particle configurations
  $\Omega = \prod_{x \in V} \Omega_x$.
- `Papers.arxiv_2312_15532.edgeGeneratorLinear`,
  `Papers.arxiv_2312_15532.siteGeneratorLinear`,
  `Papers.arxiv_2312_15532.stirringGeneratorLinear`: edge, site, and full Markov generators
  acting on observables $f : \Omega \to \mathbb{R}$, together with their canonical matrix
  representations `edgeGeneratorMatrix`, `siteGeneratorMatrix`, and `stirringGeneratorMatrix`.
- `Papers.arxiv_2312_15532.isMarkovGenerator_stirringGeneratorMatrix`: proof that the matrix
  generator satisfies `Matrix.IsMarkovGenerator` for nonnegative conductances, couplings, and
  reservoir rates.

## Source correspondence

- Section 2.1: exclusion constraint and species/hole indexing.
- Section 2.2: `\eqref{stateSpace}`, `\eqref{Generator}`,
  `\eqref{edgeGenerator}`, `\eqref{siteGenerator}`, plus dimension formula $M_\nu$ of Section 2.4.

## Formalization Notes

None in Sections 2.1–2.2.
-/

@[expose] public section

namespace Papers.arxiv_2312_15532

open Finset BigOperators Matrix ProbabilityTheory

/-! ### Species and hole indexing -/

/-- Embedding of particle species $a \in \{1, \dots, N - 1\}$ into all site labels
$A \in \{1, \dots, N\}$. -/
def speciesIdx {N : ℕ} (a : Fin (N - 1)) : Fin N :=
  ⟨a.1, by omega⟩

@[simp, grind =]
theorem val_speciesIdx {N : ℕ} (a : Fin (N - 1)) : (speciesIdx a).1 = a.1 := rfl

theorem speciesIdx_injective {N : ℕ} : Function.Injective (speciesIdx (N := N)) := by
  intro a b h
  exact Fin.ext (congrArg (Fin.val (n := N)) h)

/-- The hole (vacancy) index $N$ among site labels $\{1, \dots, N\}$, represented in 0-based
`Fin N` coordinates as `N - 1`. -/
def holeIdx (N : ℕ) [NeZero N] : Fin N :=
  ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩

@[simp, grind =]
theorem val_holeIdx (N : ℕ) [NeZero N] : (holeIdx N).1 = N - 1 := rfl

@[simp]
theorem speciesIdx_ne_holeIdx {N : ℕ} [NeZero N] (a : Fin (N - 1)) :
    speciesIdx a ≠ holeIdx N := by
  intro h
  have hv := congrArg Fin.val h
  simp only [val_speciesIdx, val_holeIdx] at hv
  omega

@[simp]
theorem holeIdx_ne_speciesIdx {N : ℕ} [NeZero N] (a : Fin (N - 1)) :
    holeIdx N ≠ speciesIdx a :=
  (speciesIdx_ne_holeIdx a).symm

/-- Every label $A \in \{1, \dots, N\}$ is either a particle species $a \in \{1, \dots, N - 1\}$
or the hole label $N$. -/
theorem eq_speciesIdx_or_eq_holeIdx {N : ℕ} [NeZero N] (A : Fin N) :
    (∃ a : Fin (N - 1), A = speciesIdx a) ∨ A = holeIdx N := by
  by_cases h : A.1 < N - 1
  · exact Or.inl ⟨⟨A.1, h⟩, by ext; rfl⟩
  · right
    ext
    simp only [val_holeIdx]
    omega

/-- Decomposition of a sum over all site labels $\{1, \dots, N\}$ into the particle species
$\{1, \dots, N - 1\}$ plus the hole index $N$. -/
theorem sum_fin_eq_sum_speciesIdx_add_holeIdx {N : ℕ} [NeZero N] {M : Type*} [AddCommMonoid M]
    (f : Fin N → M) :
    ∑ A : Fin N, f A = (∑ a : Fin (N - 1), f (speciesIdx a)) + f (holeIdx N) := by
  rcases N with _ | n
  · exact (NeZero.ne 0 rfl).elim
  · exact Fin.sum_univ_castSucc f

/-! ### Single-site and graph configuration spaces -/

/-- Single-site occupation space
$\Omega_x = \{ n \in \mathbb{N}_0^N : \sum_{A=1}^N n_A = \nu \}$ hosting $\nu$ total particles
and holes across $N$ labels. -/
@[ext]
structure SiteOccupation (N ν : ℕ) where
  /-- Number of particles of species $A$ (or holes when $A$ is the hole index) at the site. -/
  count : Fin N → ℕ
  /-- Exclusion constraint fixing the total count of particles plus holes to $\nu$. -/
  sum_count : ∑ A : Fin N, count A = ν
  deriving DecidableEq

instance instCoeFunSiteOccupation {N ν : ℕ} :
    CoeFun (SiteOccupation N ν) (fun _ ↦ Fin N → ℕ) :=
  ⟨SiteOccupation.count⟩

@[simp, grind =]
theorem siteOccupation_sum {N ν : ℕ} (n : SiteOccupation N ν) :
    ∑ A : Fin N, n A = ν :=
  n.sum_count

theorem siteOccupation_le {N ν : ℕ} (n : SiteOccupation N ν) (A : Fin N) :
    n A ≤ ν :=
  calc
    n A ≤ ∑ B : Fin N, n B := single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ A)
    _ = ν := n.sum_count

theorem siteOccupation_hole_eq {N ν : ℕ} [NeZero N] (n : SiteOccupation N ν) :
    n (holeIdx N) = ν - ∑ a : Fin (N - 1), n (speciesIdx a) := by
  have h := n.sum_count
  rw [sum_fin_eq_sum_speciesIdx_add_holeIdx] at h
  omega

theorem siteOccupation_sum_species_le {N ν : ℕ} [NeZero N] (n : SiteOccupation N ν) :
    ∑ a : Fin (N - 1), n (speciesIdx a) ≤ ν := by
  have h := n.sum_count
  rw [sum_fin_eq_sum_speciesIdx_add_holeIdx] at h
  omega

/-- Canonical equivalence between `SiteOccupation N ν` and
Mathlib's `Finset.Nat.antidiagonalTuple`. -/
def siteOccupationEquivAntidiagonalTuple (N ν : ℕ) :
    SiteOccupation N ν ≃ { f : Fin N → ℕ // f ∈ Finset.Nat.antidiagonalTuple N ν } where
  toFun n := ⟨n.count, Finset.Nat.mem_antidiagonalTuple.mpr n.sum_count⟩
  invFun f := ⟨f.1, Finset.Nat.mem_antidiagonalTuple.mp f.2⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

@[simp, grind =]
theorem coe_siteOccupationEquivAntidiagonalTuple_symm {N ν : ℕ}
    (f : { f : Fin N → ℕ // f ∈ Finset.Nat.antidiagonalTuple N ν }) :
    (((siteOccupationEquivAntidiagonalTuple N ν).symm f : SiteOccupation N ν) : Fin N → ℕ) = f.1 :=
  rfl

instance instFintypeSiteOccupation (N ν : ℕ) : Fintype (SiteOccupation N ν) :=
  Fintype.ofEquiv _ (siteOccupationEquivAntidiagonalTuple N ν).symm

/-- Single-site state with all $\nu$ available slots occupied by holes. -/
def allHolesOccupation (N ν : ℕ) [NeZero N] : SiteOccupation N ν where
  count A := if A = holeIdx N then ν else 0
  sum_count := by simp

instance instNonemptySiteOccupation (N ν : ℕ) [NeZero N] : Nonempty (SiteOccupation N ν) :=
  ⟨allHolesOccupation N ν⟩

@[simp, grind =]
theorem allHolesOccupation_apply {N ν : ℕ} [NeZero N] (A : Fin N) :
    allHolesOccupation N ν A = if A = holeIdx N then ν else 0 := rfl

private lemma length_antidiagonalTuple_succ :
    ∀ (k ν : ℕ), (List.Nat.antidiagonalTuple (k + 1) ν).length = (k + ν).choose ν
  | 0, ν => by
    simp
  | k + 1, ν => by
    rw [List.Nat.antidiagonalTuple, List.length_flatMap]
    have hsum : ((List.Nat.antidiagonal ν).map
        fun ni ↦ ((List.Nat.antidiagonalTuple (k + 1) ni.2).map
          fun x ↦ Fin.cons (α := fun _ ↦ ℕ) ni.1 x).length).sum =
        ∑ p ∈ antidiagonal ν, (k + p.2).choose p.2 := by
      rw [Finset.sum_eq_multiset_sum]
      change ((List.Nat.antidiagonal ν).map _).sum =
        (Multiset.map (fun p : ℕ × ℕ ↦ (k + p.2).choose p.2)
          (List.Nat.antidiagonal ν : Multiset (ℕ × ℕ))).sum
      rw [Multiset.map_coe, Multiset.sum_coe]
      congr 1
      refine List.map_congr_left fun ni _ ↦ ?_
      rw [List.length_map, length_antidiagonalTuple_succ k ni.2]
    rw [hsum, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hrefl1 : ∑ j ∈ range (ν + 1), (k + (ν - j)).choose (ν - j) =
        ∑ m ∈ range (ν + 1), (k + m).choose m := by
      simpa using (sum_range_reflect (fun m ↦ (k + m).choose m) (ν + 1))
    have hrefl : ∑ j ∈ range (ν + 1), (k + (ν - j)).choose (ν - j) =
        ∑ m ∈ range (ν + 1), (m + k).choose k := by
      rw [hrefl1]
      refine sum_congr rfl fun m _ ↦ ?_
      rw [Nat.add_comm m k]
      exact (Nat.choose_symm_add (a := k) (b := m)).symm
    rw [hrefl, Nat.sum_range_add_choose]
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      Nat.choose_symm_add (a := k + 1) (b := ν)

/-- Dimension $M_\nu = \binom{N + \nu - 1}{\nu}$ of the single-site state space $\Omega_x$
(Section 2.4, equation (2.4.3)). -/
theorem card_siteOccupation {N ν : ℕ} (hN : 0 < N) :
    Fintype.card (SiteOccupation N ν) = (N + ν - 1).choose ν := by
  rw [Fintype.card_congr (siteOccupationEquivAntidiagonalTuple N ν), Fintype.card_coe]
  rcases N with _ | k
  · exact absurd hN (Nat.lt_irrefl 0)
  · simpa [Finset.Nat.antidiagonalTuple, Multiset.Nat.antidiagonalTuple] using
      length_antidiagonalTuple_succ k ν

/-- Factorial form $M_\nu \cdot \nu! (N - 1)! = (N + \nu - 1)!$ of the single-site state-space
dimension (equation (2.4.3)). -/
theorem card_siteOccupation_mul_factorial {N ν : ℕ} (hN : 0 < N) :
    Fintype.card (SiteOccupation N ν) * (ν.factorial * (N - 1).factorial) =
      (N + ν - 1).factorial := by
  rw [card_siteOccupation hN, mul_comm ν.factorial]
  have hle : ν ≤ N + ν - 1 := by omega
  have hsub : N + ν - 1 - ν = N - 1 := by omega
  simpa [hsub, mul_comm, mul_left_comm, mul_assoc] using Nat.choose_mul_factorial_mul_factorial hle

/-- Full particle configuration space $\Omega = \prod_{x \in V} \Omega_x$ on a vertex type $V$. -/
abbrev StirringConfig (V : Type*) (N ν : ℕ) : Type _ :=
  V → SiteOccupation N ν

/-! ### Elementary single-site and edge transitions -/

/-- Single-site transition $n + \delta_A - \delta_B$: when $n_B > 0$, replaces one particle/hole
of label $B$ by one of label $A$; when $n_B = 0$, leaves $n$ unchanged. -/
def siteTransfer {N ν : ℕ} (n : SiteOccupation N ν) (A B : Fin N) : SiteOccupation N ν :=
  if h : 0 < n B then
    { count := fun C ↦ (if C = B then n C - 1 else n C) + (if C = A then 1 else 0)
      sum_count := by
        have hpt : ∀ C : Fin N,
            (if C = B then n C - 1 else n C) + (if C = B then 1 else 0) = n C := by
          intro C
          split_ifs with hCB
          · subst hCB; omega
          · omega
        have hsumB : (∑ C : Fin N, if C = B then n C - 1 else n C) + 1 = ν := by
          have h2 : ∑ C : Fin N,
              ((if C = B then n C - 1 else n C) + (if C = B then 1 else 0)) =
              ∑ C : Fin N, n C :=
            sum_congr rfl fun C _ ↦ hpt C
          simpa [sum_add_distrib, n.sum_count] using h2
        simpa [sum_add_distrib] using hsumB }
  else n

@[simp, grind =]
theorem siteTransfer_self {N ν : ℕ} (n : SiteOccupation N ν) (A : Fin N) :
    siteTransfer n A A = n := by
  unfold siteTransfer
  split_ifs with h
  · ext C
    by_cases hCA : C = A
    · subst hCA; simp; omega
    · simp [hCA]
  · rfl

theorem siteTransfer_of_eq_zero {N ν : ℕ} {n : SiteOccupation N ν} {B : Fin N}
    (h : n B = 0) (A : Fin N) : siteTransfer n A B = n := by
  simp [siteTransfer, h]

theorem siteTransfer_apply_of_pos {N ν : ℕ} {n : SiteOccupation N ν} {A B : Fin N}
    (h : 0 < n B) (C : Fin N) :
    siteTransfer n A B C = (if C = B then n C - 1 else n C) + (if C = A then 1 else 0) := by
  simp [siteTransfer, h]

theorem siteTransfer_pos {N ν : ℕ} {n : SiteOccupation N ν} {A B : Fin N} (h : 0 < n B) :
    0 < siteTransfer n A B A := by
  rw [siteTransfer_apply_of_pos h]
  simp

theorem siteTransfer_involutive {N ν : ℕ} {n : SiteOccupation N ν} {A B : Fin N}
    (h : 0 < n B) : siteTransfer (siteTransfer n A B) B A = n := by
  ext C
  rw [siteTransfer_apply_of_pos (siteTransfer_pos h), siteTransfer_apply_of_pos h]
  by_cases hCA : C = A <;> by_cases hCB : C = B
  · subst hCA; subst hCB; simp; omega
  · subst hCA; simp [hCB]
  · subst hCB; simp [hCA]; omega
  · simp [hCA, hCB]

theorem siteTransfer_ne_self_of_ne {N ν : ℕ} {n : SiteOccupation N ν} {A B : Fin N}
    (h : 0 < n B) (hAB : A ≠ B) : siteTransfer n A B ≠ n := by
  intro hEq
  have hA := congrArg (fun m : SiteOccupation N ν ↦ m A) hEq
  rw [siteTransfer_apply_of_pos h] at hA
  simp only [hAB, ↓reduceIte] at hA
  omega

/-- Configuration $\mathbf{n} + \boldsymbol{\delta}_A^x - \boldsymbol{\delta}_B^x$ replacing one
particle/hole of label $B$ at site $x$ with label $A$ (equation `\eqref{siteGenerator}`). -/
def replaceSite {V : Type*} [DecidableEq V] {N ν : ℕ} (n : StirringConfig V N ν)
    (x : V) (A B : Fin N) : StirringConfig V N ν :=
  Function.update n x (siteTransfer (n x) A B)

@[simp, grind =]
theorem replaceSite_same {V : Type*} [DecidableEq V] {N ν : ℕ} (n : StirringConfig V N ν)
    (x : V) (A B : Fin N) : replaceSite n x A B x = siteTransfer (n x) A B := by
  simp [replaceSite]

@[simp, grind =]
theorem replaceSite_of_ne {V : Type*} [DecidableEq V] {N ν : ℕ} (n : StirringConfig V N ν)
    {x z : V} (hzx : z ≠ x) (A B : Fin N) : replaceSite n x A B z = n z := by
  simp [replaceSite, hzx]

@[simp]
theorem replaceSite_self_label {V : Type*} [DecidableEq V] {N ν : ℕ} (n : StirringConfig V N ν)
    (x : V) (A : Fin N) : replaceSite n x A A = n := by
  ext z C
  by_cases hzx : z = x <;> simp [replaceSite, hzx]

/-- Configuration $\mathbf{n} - \boldsymbol{\delta}_A^x + \boldsymbol{\delta}_B^x +
\boldsymbol{\delta}_A^y - \boldsymbol{\delta}_B^y$ swapping label $A$ at site $x$ with label $B$
at site $y$ (equation `\eqref{edgeGenerator}`). -/
def swapSites {V : Type*} [DecidableEq V] {N ν : ℕ} (n : StirringConfig V N ν)
    (x y : V) (A B : Fin N) : StirringConfig V N ν :=
  if x = y then n
  else Function.update (Function.update n x (siteTransfer (n x) B A)) y (siteTransfer (n y) A B)

@[simp]
theorem swapSites_self_vertex {V : Type*} [DecidableEq V] {N ν : ℕ} (n : StirringConfig V N ν)
    (x : V) (A B : Fin N) : swapSites n x x A B = n := by
  simp [swapSites]

@[simp]
theorem swapSites_self_label {V : Type*} [DecidableEq V] {N ν : ℕ} (n : StirringConfig V N ν)
    (x y : V) (A : Fin N) : swapSites n x y A A = n := by
  by_cases hxy : x = y
  · simp [swapSites, hxy]
  · ext z C
    by_cases hzy : z = y
    · subst hzy; simp [swapSites, hxy]
    · by_cases hzx : z = x
      · subst hzx; simp [swapSites, hxy]
      · simp [swapSites, hxy, hzy]

theorem swapSites_left {V : Type*} [DecidableEq V] {N ν : ℕ} (n : StirringConfig V N ν)
    {x y : V} (hxy : x ≠ y) (A B : Fin N) :
    swapSites n x y A B x = siteTransfer (n x) B A := by
  simp [swapSites, hxy]

theorem swapSites_right {V : Type*} [DecidableEq V] {N ν : ℕ} (n : StirringConfig V N ν)
    {x y : V} (hxy : x ≠ y) (A B : Fin N) :
    swapSites n x y A B y = siteTransfer (n y) A B := by
  simp [swapSites, hxy]

theorem swapSites_other {V : Type*} [DecidableEq V] {N ν : ℕ} (n : StirringConfig V N ν)
    {x y z : V} (hzx : z ≠ x) (hzy : z ≠ y) (A B : Fin N) :
    swapSites n x y A B z = n z := by
  by_cases hxy : x = y
  · simp [swapSites, hxy]
  · simp [swapSites, hxy, hzx, hzy]

theorem swapSites_comm {V : Type*} [DecidableEq V] {N ν : ℕ} (n : StirringConfig V N ν)
    (x y : V) (A B : Fin N) : swapSites n x y A B = swapSites n y x B A := by
  by_cases hxy : x = y
  · subst hxy; simp
  · ext z C
    by_cases hzx : z = x
    · subst hzx; rw [swapSites_left n hxy, swapSites_right n (Ne.symm hxy)]
    · by_cases hzy : z = y
      · subst hzy; rw [swapSites_right n hxy, swapSites_left n (Ne.symm hxy)]
      · rw [swapSites_other n hzx hzy, swapSites_other n hzy hzx]

theorem swapSites_involutive {V : Type*} [DecidableEq V] {N ν : ℕ} {n : StirringConfig V N ν}
    {x y : V} {A B : Fin N} (hx : 0 < n x A) (hy : 0 < n y B) :
    swapSites (swapSites n x y A B) x y B A = n := by
  by_cases hxy : x = y
  · subst hxy; simp
  · ext z C
    by_cases hzx : z = x
    · subst hzx
      rw [swapSites_left _ hxy, swapSites_left _ hxy, siteTransfer_involutive hx]
    · by_cases hzy : z = y
      · subst hzy
        rw [swapSites_right _ hxy, swapSites_right _ hxy, siteTransfer_involutive hy]
      · rw [swapSites_other _ hzx hzy, swapSites_other _ hzx hzy]

/-! ### Edge, site, and full Markov generators (Section 2.2) -/

/-- Edge generator $\mathcal{L}_{x,y}$ acting on observables $f : \Omega \to \mathbb{R}$
(equation `\eqref{edgeGenerator}`):
$\mathcal{L}_{x,y} f(\mathbf{n}) = \sum_{A,B=1}^N n_A^x n_B^y
  [f(\mathbf{n} - \delta_A^x + \delta_B^x + \delta_A^y - \delta_B^y) - f(\mathbf{n})]$. -/
noncomputable def edgeGeneratorLinear {V : Type*} [DecidableEq V] {N ν : ℕ} (x y : V) :
    Module.End ℝ (StirringConfig V N ν → ℝ) where
  toFun f n := ∑ A : Fin N, ∑ B : Fin N,
    (n x A : ℝ) * (n y B : ℝ) * (f (swapSites n x y A B) - f n)
  map_add' f g := by
    ext n; simp only [Pi.add_apply, ← sum_add_distrib]; congr 1; ext A; congr 1; ext B; ring
  map_smul' c f := by
    ext n; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    congr 1; ext A; congr 1; ext B; ring

@[simp, grind =]
theorem edgeGeneratorLinear_apply {V : Type*} [DecidableEq V] {N ν : ℕ} (x y : V)
    (f : StirringConfig V N ν → ℝ) (n : StirringConfig V N ν) :
    edgeGeneratorLinear x y f n = ∑ A : Fin N, ∑ B : Fin N,
      (n x A : ℝ) * (n y B : ℝ) * (f (swapSites n x y A B) - f n) := rfl

theorem edgeGeneratorLinear_symm {V : Type*} [DecidableEq V] {N ν : ℕ} (x y : V) :
    edgeGeneratorLinear (N := N) (ν := ν) x y = edgeGeneratorLinear y x := by
  ext f n
  simp only [edgeGeneratorLinear_apply]
  rw [sum_comm]
  refine sum_congr rfl fun B _ ↦ sum_congr rfl fun A _ ↦ ?_
  rw [swapSites_comm n x y A B]
  ring

@[simp]
theorem edgeGeneratorLinear_self {V : Type*} [DecidableEq V] {N ν : ℕ} (x : V) :
    edgeGeneratorLinear (N := N) (ν := ν) x x = 0 := by
  ext f n
  simp [edgeGeneratorLinear_apply]

/-- Edge generator $\mathcal{L}_e$ lifted canonically to an undirected pair $e \in \mathrm{Sym2}(V)$
via symmetry $\mathcal{L}_{x,y} = \mathcal{L}_{y,x}$. -/
noncomputable def sym2EdgeGeneratorLinear {V : Type*} [DecidableEq V] {N ν : ℕ} (e : Sym2 V) :
    Module.End ℝ (StirringConfig V N ν → ℝ) :=
  Sym2.lift ⟨edgeGeneratorLinear (N := N) (ν := ν), edgeGeneratorLinear_symm⟩ e

@[simp, grind =]
theorem sym2EdgeGeneratorLinear_mk {V : Type*} [DecidableEq V] {N ν : ℕ} (x y : V) :
    sym2EdgeGeneratorLinear (N := N) (ν := ν) s(x, y) = edgeGeneratorLinear x y := rfl

/-- Site generator $\mathcal{L}_x$ acting on observables $f : \Omega \to \mathbb{R}$
(equation `\eqref{siteGenerator}`):
$\mathcal{L}_x f(\mathbf{n}) = \sum_{A,B=1}^N \alpha_A^x n_B^x
  [f(\mathbf{n} + \delta_A^x - \delta_B^x) - f(\mathbf{n})]$. -/
noncomputable def siteGeneratorLinear {V : Type*} [DecidableEq V] {N ν : ℕ}
    (α : V → Fin N → ℝ) (x : V) : Module.End ℝ (StirringConfig V N ν → ℝ) where
  toFun f n := ∑ A : Fin N, ∑ B : Fin N,
    α x A * (n x B : ℝ) * (f (replaceSite n x A B) - f n)
  map_add' f g := by
    ext n; simp only [Pi.add_apply, ← sum_add_distrib]; congr 1; ext A; congr 1; ext B; ring
  map_smul' c f := by
    ext n; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    congr 1; ext A; congr 1; ext B; ring

@[simp, grind =]
theorem siteGeneratorLinear_apply {V : Type*} [DecidableEq V] {N ν : ℕ}
    (α : V → Fin N → ℝ) (x : V) (f : StirringConfig V N ν → ℝ) (n : StirringConfig V N ν) :
    siteGeneratorLinear α x f n = ∑ A : Fin N, ∑ B : Fin N,
      α x A * (n x B : ℝ) * (f (replaceSite n x A B) - f n) := rfl

/-- Full infinitesimal generator $\mathcal{L} = \sum_{e \in \mathcal{E}} \omega_e \mathcal{L}_e +
\sum_{x \in V} \Gamma_x \mathcal{L}_x$ of the open multispecies stirring process on a finite
undirected graph $G = (V, \mathcal{E})$ (equation `\eqref{Generator}`). -/
noncomputable def stirringGeneratorLinear {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (ω : Sym2 V → ℝ) (Γ : V → ℝ)
    (α : V → Fin N → ℝ) : Module.End ℝ (StirringConfig V N ν → ℝ) :=
  (∑ e ∈ G.edgeFinset, ω e • sym2EdgeGeneratorLinear e) +
    ∑ x : V, Γ x • siteGeneratorLinear α x

@[simp, grind =]
theorem stirringGeneratorLinear_apply {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (ω : Sym2 V → ℝ) (Γ : V → ℝ)
    (α : V → Fin N → ℝ) (f : StirringConfig V N ν → ℝ) (n : StirringConfig V N ν) :
    stirringGeneratorLinear G ω Γ α f n =
      (∑ e ∈ G.edgeFinset, ω e * sym2EdgeGeneratorLinear e f n) +
        ∑ x : V, Γ x * siteGeneratorLinear α x f n := by
  simp [stirringGeneratorLinear, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply]

/-! ### Matrix representations and `Matrix.IsMarkovGenerator` -/

/-- Transition rate kernel for a single edge $(x, y)$ before diagonal normalization. -/
noncomputable def edgeRateKernel {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ} (x y : V)
    (n m : StirringConfig V N ν) : ℝ :=
  ∑ A : Fin N, ∑ B : Fin N,
    if m = swapSites n x y A B then (n x A : ℝ) * (n y B : ℝ) else 0

@[simp, grind =]
theorem edgeRateKernel_apply {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ} (x y : V)
    (n m : StirringConfig V N ν) :
    edgeRateKernel x y n m = ∑ A : Fin N, ∑ B : Fin N,
      if m = swapSites n x y A B then (n x A : ℝ) * (n y B : ℝ) else 0 := rfl

/-- Matrix representation of the edge generator $\mathcal{L}_{x,y}$ on $\mathbb{R}^\Omega$. -/
noncomputable def edgeGeneratorMatrix {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ} (x y : V) :
    Matrix (StirringConfig V N ν) (StirringConfig V N ν) ℝ :=
  jumpRateMatrix (edgeRateKernel x y)

theorem edgeGeneratorMatrix_def {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ} (x y : V) :
    edgeGeneratorMatrix (N := N) (ν := ν) x y = jumpRateMatrix (edgeRateKernel x y) := rfl

theorem edgeGeneratorMatrix_mulVec {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (x y : V) (f : StirringConfig V N ν → ℝ) :
    edgeGeneratorMatrix x y *ᵥ f = edgeGeneratorLinear x y f := by
  rw [edgeGeneratorMatrix, jumpRateMatrix_mulVec]
  ext n
  rw [jumpGenerator_apply, edgeGeneratorLinear_apply]
  simp only [edgeRateKernel, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun A _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun B _ ↦ ?_
  simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]

@[simp, grind =]
theorem edgeGeneratorMatrix_mulVec_apply {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (x y : V) (f : StirringConfig V N ν → ℝ) (n : StirringConfig V N ν) :
    (edgeGeneratorMatrix x y *ᵥ f) n = edgeGeneratorLinear x y f n :=
  congrFun (edgeGeneratorMatrix_mulVec x y f) n

theorem edgeGeneratorMatrix_symm {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ} (x y : V) :
    edgeGeneratorMatrix (N := N) (ν := ν) x y = edgeGeneratorMatrix y x := by
  ext n m
  have h := congrFun (edgeGeneratorMatrix_mulVec x y (Pi.single m 1)) n
  have h' := congrFun (edgeGeneratorMatrix_mulVec y x (Pi.single m 1)) n
  rw [edgeGeneratorLinear_symm] at h
  have hm1 : (edgeGeneratorMatrix x y *ᵥ Pi.single m 1) n = edgeGeneratorMatrix x y n m := by
    simp [mulVec, dotProduct, Pi.single_apply]
  have hm2 : (edgeGeneratorMatrix y x *ᵥ Pi.single m 1) n = edgeGeneratorMatrix y x n m := by
    simp [mulVec, dotProduct, Pi.single_apply]
  linarith

theorem isMarkovGenerator_edgeGeneratorMatrix {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (x y : V) : (edgeGeneratorMatrix (N := N) (ν := ν) x y).IsMarkovGenerator := by
  rw [edgeGeneratorMatrix, isMarkovGenerator_jumpRateMatrix_iff]
  refine hasNonnegOffDiag_of_nonneg fun n m ↦ sum_nonneg fun A _ ↦ sum_nonneg fun B _ ↦ ?_
  split_ifs <;> positivity

/-- Matrix edge generator lifted to an undirected pair $e \in \mathrm{Sym2}(V)$. -/
noncomputable def sym2EdgeGeneratorMatrix {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (e : Sym2 V) : Matrix (StirringConfig V N ν) (StirringConfig V N ν) ℝ :=
  Sym2.lift ⟨edgeGeneratorMatrix (N := N) (ν := ν), edgeGeneratorMatrix_symm⟩ e

@[simp, grind =]
theorem sym2EdgeGeneratorMatrix_mk {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ} (x y : V) :
    sym2EdgeGeneratorMatrix (N := N) (ν := ν) s(x, y) = edgeGeneratorMatrix x y := rfl

theorem sym2EdgeGeneratorMatrix_mulVec {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (e : Sym2 V) (f : StirringConfig V N ν → ℝ) :
    sym2EdgeGeneratorMatrix e *ᵥ f = sym2EdgeGeneratorLinear e f := by
  induction e using Sym2.ind with
  | _ x y => exact edgeGeneratorMatrix_mulVec x y f

theorem isMarkovGenerator_sym2EdgeGeneratorMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {N ν : ℕ} (e : Sym2 V) : (sym2EdgeGeneratorMatrix (N := N) (ν := ν) e).IsMarkovGenerator := by
  induction e using Sym2.ind with
  | _ x y => exact isMarkovGenerator_edgeGeneratorMatrix x y

/-- Transition rate kernel for a single reservoir site $x$ before diagonal normalization. -/
noncomputable def siteRateKernel {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (α : V → Fin N → ℝ) (x : V) (n m : StirringConfig V N ν) : ℝ :=
  ∑ A : Fin N, ∑ B : Fin N,
    if m = replaceSite n x A B then α x A * (n x B : ℝ) else 0

@[simp, grind =]
theorem siteRateKernel_apply {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (α : V → Fin N → ℝ) (x : V) (n m : StirringConfig V N ν) :
    siteRateKernel α x n m = ∑ A : Fin N, ∑ B : Fin N,
      if m = replaceSite n x A B then α x A * (n x B : ℝ) else 0 := rfl

/-- Matrix representation of the site generator $\mathcal{L}_x$ on $\mathbb{R}^\Omega$. -/
noncomputable def siteGeneratorMatrix {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (α : V → Fin N → ℝ) (x : V) :
    Matrix (StirringConfig V N ν) (StirringConfig V N ν) ℝ :=
  jumpRateMatrix (siteRateKernel α x)

theorem siteGeneratorMatrix_def {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (α : V → Fin N → ℝ) (x : V) :
    siteGeneratorMatrix (ν := ν) α x = jumpRateMatrix (siteRateKernel α x) := rfl

theorem siteGeneratorMatrix_mulVec {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (α : V → Fin N → ℝ) (x : V) (f : StirringConfig V N ν → ℝ) :
    siteGeneratorMatrix α x *ᵥ f = siteGeneratorLinear α x f := by
  rw [siteGeneratorMatrix, jumpRateMatrix_mulVec]
  ext n
  rw [jumpGenerator_apply, siteGeneratorLinear_apply]
  simp only [siteRateKernel, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun A _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun B _ ↦ ?_
  simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]

@[simp, grind =]
theorem siteGeneratorMatrix_mulVec_apply {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (α : V → Fin N → ℝ) (x : V) (f : StirringConfig V N ν → ℝ) (n : StirringConfig V N ν) :
    (siteGeneratorMatrix α x *ᵥ f) n = siteGeneratorLinear α x f n :=
  congrFun (siteGeneratorMatrix_mulVec α x f) n

theorem isMarkovGenerator_siteGeneratorMatrix {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    {α : V → Fin N → ℝ} {x : V} (hα : ∀ A : Fin N, 0 ≤ α x A) :
    (siteGeneratorMatrix (ν := ν) α x).IsMarkovGenerator := by
  rw [siteGeneratorMatrix, isMarkovGenerator_jumpRateMatrix_iff]
  refine hasNonnegOffDiag_of_nonneg fun n m ↦ sum_nonneg fun A _ ↦ sum_nonneg fun B _ ↦ ?_
  split_ifs
  · exact mul_nonneg (hα A) (Nat.cast_nonneg _)
  · exact le_rfl

/-- Matrix representation of the full open multispecies stirring generator $\mathcal{L}$
(equation `\eqref{Generator}`). -/
noncomputable def stirringGeneratorMatrix {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (ω : Sym2 V → ℝ) (Γ : V → ℝ)
    (α : V → Fin N → ℝ) : Matrix (StirringConfig V N ν) (StirringConfig V N ν) ℝ :=
  (∑ e ∈ G.edgeFinset, ω e • sym2EdgeGeneratorMatrix e) +
    ∑ x : V, Γ x • siteGeneratorMatrix α x

theorem stirringGeneratorMatrix_def {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (ω : Sym2 V → ℝ) (Γ : V → ℝ)
    (α : V → Fin N → ℝ) :
    stirringGeneratorMatrix (ν := ν) G ω Γ α =
      (∑ e ∈ G.edgeFinset, ω e • sym2EdgeGeneratorMatrix e) +
        ∑ x : V, Γ x • siteGeneratorMatrix α x := rfl

theorem stirringGeneratorMatrix_mulVec {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (ω : Sym2 V → ℝ) (Γ : V → ℝ)
    (α : V → Fin N → ℝ) (f : StirringConfig V N ν → ℝ) :
    stirringGeneratorMatrix G ω Γ α *ᵥ f = stirringGeneratorLinear G ω Γ α f := by
  ext n
  simp [stirringGeneratorMatrix, stirringGeneratorLinear_apply, add_mulVec, sum_mulVec, smul_mulVec,
    sym2EdgeGeneratorMatrix_mulVec, siteGeneratorMatrix_mulVec]

@[simp, grind =]
theorem stirringGeneratorMatrix_mulVec_apply {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (ω : Sym2 V → ℝ) (Γ : V → ℝ)
    (α : V → Fin N → ℝ) (f : StirringConfig V N ν → ℝ) (n : StirringConfig V N ν) :
    (stirringGeneratorMatrix G ω Γ α *ᵥ f) n = stirringGeneratorLinear G ω Γ α f n :=
  congrFun (stirringGeneratorMatrix_mulVec G ω Γ α f) n

/-- Nonnegative edge conductances, reservoir couplings, and site injection/removal rates make
$\mathcal{L}$ a genuine finite-state Markov generator (`Matrix.IsMarkovGenerator`). -/
theorem isMarkovGenerator_stirringGeneratorMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {N ν : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    {ω : Sym2 V → ℝ} {Γ : V → ℝ} {α : V → Fin N → ℝ}
    (hω : ∀ e ∈ G.edgeFinset, 0 ≤ ω e) (hΓ : ∀ x : V, 0 ≤ Γ x)
    (hα : ∀ x : V, ∀ A : Fin N, 0 ≤ α x A) :
    (stirringGeneratorMatrix (ν := ν) G ω Γ α).IsMarkovGenerator := by
  have hedge : Matrix.IsMarkovGenerator
      (∑ e ∈ G.edgeFinset, ω e • sym2EdgeGeneratorMatrix (N := N) (ν := ν) e) := by
    refine Finset.sum_induction _ Matrix.IsMarkovGenerator
      (fun _ _ h₁ h₂ ↦ h₁.add h₂) isMarkovGenerator_zero ?_
    intro e he
    exact (isMarkovGenerator_sym2EdgeGeneratorMatrix e).smul (hω e he)
  have hsite : Matrix.IsMarkovGenerator
      (∑ x : V, Γ x • siteGeneratorMatrix (ν := ν) α x) := by
    refine Finset.sum_induction _ Matrix.IsMarkovGenerator
      (fun _ _ h₁ h₂ ↦ h₁.add h₂) isMarkovGenerator_zero ?_
    intro x _
    exact (isMarkovGenerator_siteGeneratorMatrix (hα x)).smul (hΓ x)
  exact hedge.add hsite

end Papers.arxiv_2312_15532
