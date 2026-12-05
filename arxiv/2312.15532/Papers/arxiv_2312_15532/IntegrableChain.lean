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
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2312_15532.ProcessGenerator

/-!
# Integrable Open Chain and Similarity Transformations

Formalizes Section 2.5 and Section 4.4.1 of Francesco Casini, Rouven Frassek, and Cristian
Giardinà, *Duality for the multispecies stirring process with open boundaries*
(`arXiv:2312.15532v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_15532.chainGraph`, `Papers.arxiv_2312_15532.connected_chainGraph`:
  nearest-neighbor path graph on `Fin L` and its connectivity for `L ≥ 1`.
- `Papers.arxiv_2312_15532.ChainConfig`, `Papers.arxiv_2312_15532.singleSiteOccupEquiv`,
  `Papers.arxiv_2312_15532.chainConfigEquiv`: single-occupancy ($\nu = 1$) chain state space
  $\Omega' = \{1, \dots, N\}^L$ and equivalence with `StirringConfig (Fin L) N 1`.
- `Papers.arxiv_2312_15532.fundGlGen`, `Papers.arxiv_2312_15532.chainSiteOp`,
  `Papers.arxiv_2312_15532.chainGlGen`: fundamental $\mathfrak{gl}(N)$ matrix units $e_{AB}$ and
  their sitewise tensor-product embeddings $e_{AB}^x$.
- `Papers.arxiv_2312_15532.chainHamiltonian`,
  `Papers.arxiv_2312_15532.chainHamiltonian_reindex_eq_stirringGeneratorMatrix_transpose`:
  integrable $\nu = 1$ open-chain Hamiltonian $H = H_{\mathrm{left}} + H_{\mathrm{bulk}} +
  H_{\mathrm{right}}$ and exact bridge $H = \mathcal{L}^T$ for $L \ge 2$ and normalized rates.
- `Papers.arxiv_2312_15532.siteS1`, `Papers.arxiv_2312_15532.chainS1`,
  `Papers.arxiv_2312_15532.siteS2`, `Papers.arxiv_2312_15532.chainS2`,
  `Papers.arxiv_2312_15532.chainS`, `Papers.arxiv_2312_15532.chainHPrime`,
  `Papers.arxiv_2312_15532.chainHDoublePrime`: matrix-exponential similarity transformations
  $S_1, S_2, S = S_2 S_1$, transformed Hamiltonians $H' = S_1 H S_1^{-1}$ and
  $H'' = S_2 H' S_2^{-1} = S H S^{-1}$, and zero-eigenvector correspondences.

## Source correspondence

- Section 2.5: `\eqref{hamiltonian}`–
  `\eqref{ratesConditions}`.
- Section 4.4.1: `\eqref{S1Gen}`–`\eqref{similarity}`, together with
  `\eqref{goodTP-S2}`, `\eqref{S1-L1}`, and `\eqref{Tensor-S1}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_15532

open Finset BigOperators Matrix

/-! ### 1. One-dimensional chain geometry and $\nu = 1$ occupation equivalence -/

/-- Nearest-neighbor path graph on `Fin L` modeling the chain `{1, ..., L}` of Section 2.5. -/
def chainGraph (L : ℕ) : SimpleGraph (Fin L) where
  Adj x y := x.1 + 1 = y.1 ∨ y.1 + 1 = x.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Decidability of adjacency in `chainGraph L`. -/
instance instDecidableRelChainGraphAdj (L : ℕ) : DecidableRel (chainGraph L).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x.1 + 1 = y.1 ∨ y.1 + 1 = x.1))

@[simp, grind =]
theorem chainGraph_adj_iff {L : ℕ} (x y : Fin L) :
    (chainGraph L).Adj x y ↔ x.1 + 1 = y.1 ∨ y.1 + 1 = x.1 := Iff.rfl

private lemma reachable_zero_chainGraph {L : ℕ} [NeZero L] :
    ∀ k : ℕ, (hk : k < L) → (chainGraph L).Reachable ⟨0, NeZero.pos L⟩ ⟨k, hk⟩
  | 0, _ => SimpleGraph.Reachable.refl _
  | k + 1, hk =>
    (reachable_zero_chainGraph k (by omega)).trans (SimpleGraph.Adj.reachable (Or.inl rfl))

/-- Every nonempty chain graph `chainGraph L` (`L ≥ 1`) is connected. -/
theorem connected_chainGraph {L : ℕ} [NeZero L] : (chainGraph L).Connected where
  preconnected x y :=
    (reachable_zero_chainGraph x.1 x.2).symm.trans (reachable_zero_chainGraph y.1 y.2)
  nonempty := ⟨⟨0, NeZero.pos L⟩⟩

/-- Unit bulk edge conductances $\omega_e = 1$ on the chain. -/
def chainConductance (L : ℕ) : Sym2 (Fin L) → ℝ := fun _ ↦ 1

@[simp, grind =]
theorem chainConductance_apply {L : ℕ} (e : Sym2 (Fin L)) : chainConductance L e = 1 := rfl

/-- Boundary reservoir coupling $\Gamma_x = 1$ at the chain endpoints and $0$ in the interior. -/
def chainBoundaryCoupling (L : ℕ) (x : Fin L) : ℝ :=
  if x.1 = 0 ∨ x.1 + 1 = L then 1 else 0

@[simp, grind =]
theorem chainBoundaryCoupling_apply {L : ℕ} (x : Fin L) :
    chainBoundaryCoupling L x = if x.1 = 0 ∨ x.1 + 1 = L then 1 else 0 := rfl

/-- Reservoir rates assigning $\alpha$ at site $0$ and $\beta$ at site $L - 1$ ($L \ge 2$). -/
def chainReservoirRates {L N : ℕ} (α β : Fin N → ℝ) (x : Fin L) : Fin N → ℝ :=
  if x.1 = 0 then α else if x.1 + 1 = L then β else 0

@[simp, grind =]
theorem chainReservoirRates_apply {L N : ℕ} (α β : Fin N → ℝ) (x : Fin L) (A : Fin N) :
    chainReservoirRates α β x A =
      if x.1 = 0 then α A else if x.1 + 1 = L then β A else 0 := by
  unfold chainReservoirRates; split_ifs <;> rfl

/-- Single-occupancy ($\nu = 1$) chain state space $\Omega' = \{1, \dots, N\}^L$
(`\eqref{Tau-Notation}`). -/
abbrev ChainConfig (L N : ℕ) : Type := Fin L → Fin N

/-- Every single-occupancy ($\nu = 1$) site vector has a unique label $A$ with $n_A = 1$. -/
theorem existsUnique_siteOccupation_one {N : ℕ} (n : SiteOccupation N 1) :
    ∃! A : Fin N, n A = 1 := by
  obtain ⟨A, _, hA0⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := n.count)
    (by rw [n.sum_count]; exact one_ne_zero)
  have hle := siteOccupation_le n A
  refine ⟨A, by omega, fun B hB ↦ ?_⟩
  by_contra hBA
  have h2 := add_le_sum (f := fun C ↦ n C) (fun _ _ ↦ Nat.zero_le _) (mem_univ B) (mem_univ A) hBA
  rw [siteOccupation_sum] at h2; omega

/-- Equivalence between a site label $A \in \{1, \dots, N\}$ and its $\nu = 1$ occupation vector
$n_B = \delta_{A, B}$ (`\eqref{notation-change-relation}`). -/
def singleSiteOccupEquiv (N : ℕ) : Fin N ≃ SiteOccupation N 1 where
  toFun A := ⟨fun B ↦ if B = A then 1 else 0, by simp⟩
  invFun n := Fintype.choose (fun A : Fin N ↦ n A = 1) (existsUnique_siteOccupation_one n)
  left_inv A := by
    set m : SiteOccupation N 1 := ⟨fun B ↦ if B = A then 1 else 0, by simp⟩
    have h : m (Fintype.choose (fun B : Fin N ↦ m B = 1) (existsUnique_siteOccupation_one m)) =
        1 := Fintype.choose_spec (fun B : Fin N ↦ m B = 1) (existsUnique_siteOccupation_one m)
    change (if _ = A then 1 else 0) = 1 at h
    split_ifs at h with hEq
    exact hEq
  right_inv n := by
    have hA : n (Fintype.choose (fun B : Fin N ↦ n B = 1) (existsUnique_siteOccupation_one n)) =
        1 := Fintype.choose_spec (fun B : Fin N ↦ n B = 1) (existsUnique_siteOccupation_one n)
    set A := Fintype.choose (fun B : Fin N ↦ n B = 1) (existsUnique_siteOccupation_one n)
    ext B; change (if B = A then 1 else 0) = n B
    split_ifs with hBA
    · exact hBA ▸ hA.symm
    · by_contra hB0
      have h2 := add_le_sum (f := fun C ↦ n C) (fun _ _ ↦ Nat.zero_le _)
        (mem_univ B) (mem_univ A) hBA
      rw [siteOccupation_sum] at h2; omega

@[simp, grind =]
theorem singleSiteOccupEquiv_apply_count {N : ℕ} (A B : Fin N) :
    singleSiteOccupEquiv N A B = if B = A then 1 else 0 := rfl

/-- Coordinatewise equivalence $\Omega' \simeq \Omega$ identifying $\boldsymbol{\tau}$ with
$n_A^x = \delta_{\tau_x, A}$ (`\eqref{notation-change-relation}`). -/
def chainConfigEquiv (L N : ℕ) : ChainConfig L N ≃ StirringConfig (Fin L) N 1 :=
  Equiv.piCongrRight fun _ ↦ singleSiteOccupEquiv N

@[simp, grind =]
theorem chainConfigEquiv_apply {L N : ℕ} (τ : ChainConfig L N) (x : Fin L) :
    chainConfigEquiv L N τ x = singleSiteOccupEquiv N (τ x) := rfl

@[simp, grind =]
theorem chainConfigEquiv_symm_apply {L N : ℕ} (n : StirringConfig (Fin L) N 1) (x : Fin L) :
    (chainConfigEquiv L N).symm n x = (singleSiteOccupEquiv N).symm (n x) := rfl

@[simp, grind =]
theorem chainConfigEquiv_apply_count {L N : ℕ} (τ : ChainConfig L N) (x : Fin L) (A : Fin N) :
    chainConfigEquiv L N τ x A = if A = τ x then 1 else 0 := rfl

/-! ### 2. Fundamental $\mathfrak{gl}(N)$ generators and site tensor embeddings -/

/-- Fundamental $\mathfrak{gl}(N)$ matrix unit $e_{AB}$ obeying $(e_{AB})_{CD} = \delta_{AC}
\delta_{BD}$. -/
def fundGlGen {N : ℕ} (A B : Fin N) : Matrix (Fin N) (Fin N) ℝ := Matrix.single A B 1

theorem fundGlGen_def {N : ℕ} (A B : Fin N) : fundGlGen A B = Matrix.single A B 1 := rfl

@[simp, grind =]
theorem fundGlGen_apply {N : ℕ} (A B C D : Fin N) :
    fundGlGen A B C D = if A = C ∧ B = D then 1 else 0 := by simp [fundGlGen, Matrix.single_apply]

@[simp]
theorem fundGlGen_transpose {N : ℕ} (A B : Fin N) : (fundGlGen A B)ᵀ = fundGlGen B A := by
  ext C D; simp [and_comm]

@[simp]
theorem fundGlGen_mul {N : ℕ} (A B C D : Fin N) :
    fundGlGen A B * fundGlGen C D = if B = C then fundGlGen A D else 0 := by
  by_cases hBC : B = C
  · subst hBC; simp [fundGlGen]
  · simp [fundGlGen, hBC, Matrix.single_mul_single_of_ne]

/-- Resolution of the single-site identity $\sum_{A=1}^N e_{AA} = \mathbbm{1}$. -/
theorem sum_diag_fundGlGen {N : ℕ} :
    ∑ A : Fin N, fundGlGen A A = (1 : Matrix (Fin N) (Fin N) ℝ) := by
  ext C D; rw [Matrix.sum_apply, Matrix.one_apply]
  by_cases h : C = D
  · subst h; simp
  · simp [h]

/-- Single-site matrix $M \in M_N(\mathbb{R})$ lifted to act on site $x$ of
$(\mathbb{R}^N)^{\otimes L}$ and as the identity on all other sites. -/
def chainSiteOp {L N : ℕ} (x : Fin L) (M : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (ChainConfig L N) (ChainConfig L N) ℝ :=
  Matrix.of fun τ σ ↦ M (τ x) (σ x) * ∏ y ∈ univ.erase x, if τ y = σ y then 1 else 0

theorem chainSiteOp_def {L N : ℕ} (x : Fin L) (M : Matrix (Fin N) (Fin N) ℝ) :
    chainSiteOp x M =
      Matrix.of fun τ σ ↦ M (τ x) (σ x) * ∏ y ∈ univ.erase x, if τ y = σ y then 1 else 0 := rfl

@[simp, grind =]
theorem chainSiteOp_apply {L N : ℕ} (x : Fin L) (M : Matrix (Fin N) (Fin N) ℝ)
    (τ σ : ChainConfig L N) :
    chainSiteOp x M τ σ = M (τ x) (σ x) * ∏ y ∈ univ.erase x, if τ y = σ y then 1 else 0 := rfl

private def chainProdOp {L N : ℕ} (F : Fin L → Matrix (Fin N) (Fin N) ℝ) :
    Matrix (ChainConfig L N) (ChainConfig L N) ℝ :=
  Matrix.of fun τ σ ↦ ∏ x : Fin L, F x (τ x) (σ x)

private lemma chainProdOp_one (L N : ℕ) :
    chainProdOp (fun _ : Fin L ↦ (1 : Matrix (Fin N) (Fin N) ℝ)) = 1 := by
  ext τ σ; simp only [chainProdOp, of_apply, Matrix.one_apply]
  by_cases h : τ = σ
  · subst h; simp
  · obtain ⟨x, hx⟩ : ∃ x, τ x ≠ σ x := by simpa [funext_iff] using h
    simp only [h, ↓reduceIte]
    exact prod_eq_zero (mem_univ x) (by simp [hx])

private lemma chainProdOp_mul {L N : ℕ} (F G : Fin L → Matrix (Fin N) (Fin N) ℝ) :
    chainProdOp F * chainProdOp G = chainProdOp fun x ↦ F x * G x := by
  ext τ ρ; simp only [chainProdOp, Matrix.mul_apply, of_apply]
  rw [Fintype.prod_sum]; exact (sum_congr rfl fun _ _ ↦ prod_mul_distrib).symm

private lemma chainSiteOp_eq_chainProdOp {L N : ℕ} (x : Fin L) (M : Matrix (Fin N) (Fin N) ℝ) :
    chainSiteOp x M = chainProdOp (Function.update (fun _ ↦ 1) x M) := by
  ext τ σ; simp only [chainSiteOp_apply, chainProdOp, of_apply]
  rw [← mul_prod_erase univ _ (mem_univ x), Function.update_self]
  congr 1; refine prod_congr rfl fun y hy ↦ ?_
  rw [Function.update_of_ne (mem_erase.mp hy).1, Matrix.one_apply]

@[simp]
theorem chainSiteOp_zero {L N : ℕ} (x : Fin L) :
    chainSiteOp x (0 : Matrix (Fin N) (Fin N) ℝ) = 0 := by ext τ σ; simp

@[simp]
theorem chainSiteOp_one {L N : ℕ} (x : Fin L) :
    chainSiteOp x (1 : Matrix (Fin N) (Fin N) ℝ) = 1 := by
  rw [chainSiteOp_eq_chainProdOp, Function.update_eq_self, chainProdOp_one]

theorem chainSiteOp_add {L N : ℕ} (x : Fin L) (M₁ M₂ : Matrix (Fin N) (Fin N) ℝ) :
    chainSiteOp x (M₁ + M₂) = chainSiteOp x M₁ + chainSiteOp x M₂ := by ext τ σ; simp [add_mul]

theorem chainSiteOp_sub {L N : ℕ} (x : Fin L) (M₁ M₂ : Matrix (Fin N) (Fin N) ℝ) :
    chainSiteOp x (M₁ - M₂) = chainSiteOp x M₁ - chainSiteOp x M₂ := by ext τ σ; simp [sub_mul]

theorem chainSiteOp_smul {L N : ℕ} (x : Fin L) (c : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) :
    chainSiteOp x (c • M) = c • chainSiteOp x M := by ext τ σ; simp [mul_assoc]

theorem chainSiteOp_sum {L N : ℕ} {ι : Type*} (s : Finset ι) (x : Fin L)
    (F : ι → Matrix (Fin N) (Fin N) ℝ) :
    chainSiteOp x (∑ i ∈ s, F i) = ∑ i ∈ s, chainSiteOp x (F i) := by
  ext τ σ; simp [Matrix.sum_apply, sum_mul]

theorem chainSiteOp_transpose {L N : ℕ} (x : Fin L) (M : Matrix (Fin N) (Fin N) ℝ) :
    (chainSiteOp x M)ᵀ = chainSiteOp x Mᵀ := by
  ext τ σ; simp only [transpose_apply, chainSiteOp_apply]
  congr 1; exact prod_congr rfl fun _ _ ↦ by simp [eq_comm]

/-- Sitewise operator multiplication at a fixed site `x` is a matrix algebra homomorphism. -/
theorem chainSiteOp_mul {L N : ℕ} (x : Fin L) (M₁ M₂ : Matrix (Fin N) (Fin N) ℝ) :
    chainSiteOp x (M₁ * M₂) = chainSiteOp x M₁ * chainSiteOp x M₂ := by
  rw [chainSiteOp_eq_chainProdOp, chainSiteOp_eq_chainProdOp, chainSiteOp_eq_chainProdOp,
    chainProdOp_mul]
  congr 1; ext y; by_cases hyx : y = x <;> simp [hyx]

/-- Single-site operators acting at distinct sites commute. -/
theorem chainSiteOp_comm_of_ne {L N : ℕ} {x y : Fin L} (hxy : x ≠ y)
    (M₁ M₂ : Matrix (Fin N) (Fin N) ℝ) :
    chainSiteOp x M₁ * chainSiteOp y M₂ = chainSiteOp y M₂ * chainSiteOp x M₁ := by
  simp only [chainSiteOp_eq_chainProdOp, chainProdOp_mul]
  congr 1; ext z
  by_cases hzx : z = x
  · subst hzx; simp [hxy]
  · by_cases hzy : z = y
    · subst hzy; simp [hxy.symm]
    · simp [hzx, hzy]

private lemma list_prod_map_chainSiteOp_eq {L N : ℕ} (F : Fin L → Matrix (Fin N) (Fin N) ℝ) :
    ∀ (l : List (Fin L)), l.Nodup →
      (l.map fun x ↦ chainSiteOp x (F x)).prod = chainProdOp fun x ↦ if x ∈ l then F x else 1
  | [], _ => by simp [chainProdOp_one]
  | x :: xs, hnodup => by
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnodup
    rw [List.map_cons, List.prod_cons, list_prod_map_chainSiteOp_eq F xs hxs,
      chainSiteOp_eq_chainProdOp, chainProdOp_mul]
    congr 1; ext y; by_cases hyx : y = x
    · subst hyx; simp [hx]
    · simp [hyx]

private lemma prod_ofFn_chainSiteOp_eq {L N : ℕ} (F : Fin L → Matrix (Fin N) (Fin N) ℝ) :
    (List.ofFn fun x : Fin L ↦ chainSiteOp x (F x)).prod = chainProdOp F := by
  rw [List.ofFn_eq_map, list_prod_map_chainSiteOp_eq F (List.finRange L) (List.nodup_finRange L)]
  congr 1; ext x; simp [List.mem_finRange]

/-- Matrix entries of an ordered product of single-site operators across all sites `x : Fin L`
factor as the product of the single-site matrix entries. -/
theorem prod_chainSiteOp_apply {L N : ℕ} (F : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (τ σ : ChainConfig L N) :
    ((List.ofFn fun x : Fin L ↦ chainSiteOp x (F x)).prod) τ σ =
      ∏ x : Fin L, F x (τ x) (σ x) := by rw [prod_ofFn_chainSiteOp_eq]; rfl

private lemma conj_prod_chainSiteOp_single {L N : ℕ}
    {S SInv : Fin L → Matrix (Fin N) (Fin N) ℝ} (hS : ∀ x, S x * SInv x = 1)
    (y : Fin L) (M : Matrix (Fin N) (Fin N) ℝ) :
    (List.ofFn fun x : Fin L ↦ chainSiteOp x (S x)).prod * chainSiteOp y M *
      (List.ofFn fun x : Fin L ↦ chainSiteOp x (SInv x)).prod =
      chainSiteOp y (S y * M * SInv y) := by
  rw [prod_ofFn_chainSiteOp_eq, prod_ofFn_chainSiteOp_eq, chainSiteOp_eq_chainProdOp,
    chainProdOp_mul, chainProdOp_mul, chainSiteOp_eq_chainProdOp]
  congr 1; ext z; by_cases hzy : z = y
  · subst hzy; simp
  · simp [hzy, hS z]

theorem chainSiteOp_mulVec_apply {L N : ℕ} (x : Fin L) (M : Matrix (Fin N) (Fin N) ℝ)
    (f : ChainConfig L N → ℝ) (τ : ChainConfig L N) :
    (chainSiteOp x M *ᵥ f) τ = ∑ A : Fin N, M (τ x) A * f (Function.update τ x A) := by
  have hprod : ∀ σ : ChainConfig L N,
      (∏ y ∈ univ.erase x, if τ y = σ y then (1 : ℝ) else 0) =
        if σ = Function.update τ x (σ x) then 1 else 0 := by
    intro σ; split_ifs with h
    · refine prod_eq_one fun y hy ↦ ?_
      have hEq : σ y = τ y := by rw [congrFun h y, Function.update_of_ne (mem_erase.mp hy).1]
      simp [hEq]
    · obtain ⟨y, hy⟩ : ∃ y, σ y ≠ Function.update τ x (σ x) y := by simpa [funext_iff] using h
      have hyx : y ≠ x := fun hEq ↦ hy (by subst hEq; simp)
      rw [Function.update_of_ne hyx] at hy
      exact prod_eq_zero (mem_erase.mpr ⟨hyx, mem_univ y⟩) (by simp [hy.symm])
  simp only [mulVec, dotProduct, chainSiteOp_apply, hprod]
  have hbij : ∀ A : Fin N, M (τ x) A * f (Function.update τ x A) = ∑ σ : ChainConfig L N,
      if σ x = A ∧ σ = Function.update τ x (σ x) then M (τ x) (σ x) * f σ else 0 := by
    intro A; symm; rw [sum_eq_single (Function.update τ x A)]
    · simp
    · intro σ _ hne; rw [ite_eq_right_iff]; rintro ⟨hA, hσ⟩
      exact absurd (hσ.trans (by rw [hA])) hne
    · simp
  simp_rw [hbij]; rw [sum_comm]; refine sum_congr rfl fun σ _ ↦ ?_
  by_cases hσ : σ = Function.update τ x (σ x)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hσ h, mul_one]
    simp_rw [and_iff_left hσ]
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hσ, mul_zero, zero_mul]
    exact (sum_eq_zero fun A _ ↦ by simp [hσ]).symm

/-- Fundamental $\mathfrak{gl}(N)$ generator $e_{AB}^x$ acting at site $x$ of the chain. -/
def chainGlGen {L N : ℕ} (x : Fin L) (A B : Fin N) :
    Matrix (ChainConfig L N) (ChainConfig L N) ℝ := chainSiteOp x (fundGlGen A B)

theorem chainGlGen_def {L N : ℕ} (x : Fin L) (A B : Fin N) :
    chainGlGen x A B = chainSiteOp x (fundGlGen A B) := rfl

/-! ### 3. Integrable chain Hamiltonian and Markov generator bridge -/

/-- Single-site boundary reservoir matrix with entries $(\gamma_A - \delta_{A,B})_{A,B}$
(Section 2.5). -/
def boundarySiteMatrix {N : ℕ} (γ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun A B ↦ γ A - if A = B then 1 else 0

@[simp, grind =]
theorem boundarySiteMatrix_apply {N : ℕ} (γ : Fin N → ℝ) (A B : Fin N) :
    boundarySiteMatrix γ A B = γ A - if A = B then 1 else 0 := rfl

/-- When $\sum_{A=1}^N \gamma_A = 1$, `boundarySiteMatrix γ` equals
$\sum_{A,B=1}^N \gamma_A (e_{AB} - e_{BB})$ (`\eqref{siteHamiltonian}`,
`\eqref{ratesConditions}`). -/
theorem boundarySiteMatrix_eq_sum_fundGlGen {N : ℕ} {γ : Fin N → ℝ}
    (hγ : ∑ A : Fin N, γ A = 1) :
    boundarySiteMatrix γ = ∑ A : Fin N, ∑ B : Fin N, γ A • (fundGlGen A B - fundGlGen B B) := by
  ext C D
  simp only [boundarySiteMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply,
    fundGlGen_apply, smul_eq_mul, mul_sub]
  simp_rw [sum_sub_distrib]
  have h1 : ∑ A : Fin N, ∑ B : Fin N, γ A * (if A = C ∧ B = D then (1 : ℝ) else 0) = γ C := by
    rw [sum_eq_single C]
    · rw [sum_eq_single D]
      · simp
      · intro B _ hBD; simp [hBD]
      · simp
    · intro A _ hAC; exact sum_eq_zero fun B _ ↦ by simp [hAC]
    · simp
  have h2 : ∑ A : Fin N, ∑ B : Fin N, γ A * (if B = C ∧ B = D then (1 : ℝ) else 0) =
      if C = D then 1 else 0 := by
    have hB : ∀ A : Fin N, (∑ B : Fin N, γ A * (if B = C ∧ B = D then (1 : ℝ) else 0)) =
        γ A * if C = D then 1 else 0 := by
      intro A; rw [sum_eq_single C]
      · by_cases hCD : C = D <;> simp [hCD]
      · intro B _ hBC; simp [hBC]
      · simp
    simp_rw [hB, ← sum_mul, hγ, one_mul]
  rw [h1, h2]

/-- Left boundary Hamiltonian $H_{\mathrm{left}}$ acting at site $1$ (`⟨0, _⟩ : Fin L`). -/
def chainLeftHamiltonian {L N : ℕ} [NeZero L] (α : Fin N → ℝ) :
    Matrix (ChainConfig L N) (ChainConfig L N) ℝ :=
  chainSiteOp ⟨0, NeZero.pos L⟩ (boundarySiteMatrix α)

/-- Right boundary Hamiltonian $H_{\mathrm{right}}$ acting at site $L$ (`⟨L - 1, _⟩ : Fin L`). -/
def chainRightHamiltonian {L N : ℕ} [NeZero L] (β : Fin N → ℝ) :
    Matrix (ChainConfig L N) (ChainConfig L N) ℝ :=
  chainSiteOp ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ (boundarySiteMatrix β)

/-- Configuration obtained from `τ` by swapping the labels at adjacent sites `i` and `i + 1`. -/
def chainSwapConfig {L N : ℕ} (i : Fin (L - 1)) (τ : ChainConfig L N) : ChainConfig L N :=
  fun z ↦ τ (Equiv.swap ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ z)

@[simp, grind =]
theorem chainSwapConfig_apply {L N : ℕ} (i : Fin (L - 1)) (τ : ChainConfig L N) (z : Fin L) :
    chainSwapConfig i τ z = τ (Equiv.swap ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ z) := rfl

@[simp]
theorem chainSwapConfig_involutive {L N : ℕ} (i : Fin (L - 1)) (τ : ChainConfig L N) :
    chainSwapConfig i (chainSwapConfig i τ) = τ := by ext z; simp

/-- Two-site permutation operator $P_{x, x+1} = \sum_{A,B=1}^N e_{AB}^x e_{BA}^{x+1}$
(Section 2.5). -/
def chainTwoSitePerm {L N : ℕ} (i : Fin (L - 1)) :
    Matrix (ChainConfig L N) (ChainConfig L N) ℝ :=
  ∑ A : Fin N, ∑ B : Fin N,
    chainGlGen ⟨i.1, by omega⟩ A B * chainGlGen ⟨i.1 + 1, by omega⟩ B A

/-- Two-site bulk Hamiltonian density
$\mathcal{H}_{x, x+1} = \sum_{A,B=1}^N (e_{AB}^x e_{BA}^{x+1} - e_{BB}^x e_{AA}^{x+1})$
(`\eqref{edgeHamiltonian}`, `\eqref{H-corsivo}`). -/
def chainTwoSiteHamiltonian {L N : ℕ} (i : Fin (L - 1)) :
    Matrix (ChainConfig L N) (ChainConfig L N) ℝ :=
  ∑ A : Fin N, ∑ B : Fin N,
    (chainGlGen ⟨i.1, by omega⟩ A B * chainGlGen ⟨i.1 + 1, by omega⟩ B A -
      chainGlGen ⟨i.1, by omega⟩ B B * chainGlGen ⟨i.1 + 1, by omega⟩ A A)

/-- Decomposition $\mathcal{H}_{x, x+1} = P_{x, x+1} - \mathbbm{1}$ (`\eqref{H-corsivo}`). -/
theorem chainTwoSiteHamiltonian_eq_perm_sub_one {L N : ℕ} (i : Fin (L - 1)) :
    chainTwoSiteHamiltonian (N := N) i = chainTwoSitePerm i - 1 := by
  rw [chainTwoSiteHamiltonian, chainTwoSitePerm]
  simp_rw [sum_sub_distrib]; congr 1
  have hid : ∑ A : Fin N, ∑ B : Fin N,
      chainGlGen (L := L) ⟨i.1, by omega⟩ B B * chainGlGen ⟨i.1 + 1, by omega⟩ A A =
      (∑ B : Fin N, chainSiteOp ⟨i.1, by omega⟩ (fundGlGen B B)) *
        (∑ A : Fin N, chainSiteOp ⟨i.1 + 1, by omega⟩ (fundGlGen A A)) := by
    rw [sum_mul, sum_comm]; exact sum_congr rfl fun _ _ ↦ (mul_sum _ _ _).symm
  rw [hid, ← chainSiteOp_sum, ← chainSiteOp_sum, sum_diag_fundGlGen, chainSiteOp_one,
    chainSiteOp_one, Matrix.mul_one]

private lemma chainTwoSitePerm_mulVec_apply {L N : ℕ} (i : Fin (L - 1))
    (f : ChainConfig L N → ℝ) (τ : ChainConfig L N) :
    (chainTwoSitePerm i *ᵥ f) τ = f (chainSwapConfig i τ) := by
  set x : Fin L := ⟨i.1, by omega⟩
  set y : Fin L := ⟨i.1 + 1, by omega⟩
  have hxy : x ≠ y := fun h ↦ by have := congrArg Fin.val h; dsimp [x, y] at this; omega
  rw [chainTwoSitePerm]
  change ((∑ A : Fin N, ∑ B : Fin N, chainGlGen x A B * chainGlGen y B A) *ᵥ f) τ = _
  simp only [sum_mulVec, Finset.sum_apply, chainGlGen, ← mulVec_mulVec, chainSiteOp_mulVec_apply,
    fundGlGen_apply, Function.update_of_ne hxy.symm]
  rw [sum_eq_single (τ x)]
  · rw [sum_eq_single (τ y)]
    · rw [sum_eq_single (τ y)]
      · rw [sum_eq_single (τ x)]
        · simp only [true_and, ↓reduceIte, one_mul]
          congr 1; ext z
          by_cases hzy : z = y
          · subst hzy; simp [x, y]
          · by_cases hzx : z = x
            · subst hzx; simp [x, y]
            · have hsw : Equiv.swap ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ z = z :=
                Equiv.swap_apply_of_ne_of_ne hzx hzy
              simp [Function.update_of_ne hzx, Function.update_of_ne hzy, hsw]
        · intro D _ hD; simp [hD.symm]
        · simp
      · intro C _ hC; simp [hC.symm]
      · simp
    · intro B _ hB; exact sum_eq_zero fun C _ ↦ by simp [hB]
    · simp
  · intro A _ hA; exact sum_eq_zero fun B _ ↦ sum_eq_zero fun C _ ↦ by simp [hA]
  · simp

private lemma chainTwoSitePerm_apply {L N : ℕ} (i : Fin (L - 1)) (τ σ : ChainConfig L N) :
    chainTwoSitePerm i τ σ = if σ = chainSwapConfig i τ then 1 else 0 := by
  have h := chainTwoSitePerm_mulVec_apply i (Pi.single σ 1) τ
  simpa [mulVec, dotProduct, Pi.single_apply, eq_comm] using h

/-- Action $(\mathcal{H}_{x, x+1} f)(\boldsymbol{\tau}) = f(\boldsymbol{\tau}^{x \leftrightarrow
x+1}) - f(\boldsymbol{\tau})$ of the two-site Hamiltonian (`\eqref{H-corsivo}`). -/
@[simp, grind =]
theorem chainTwoSiteHamiltonian_mulVec_apply {L N : ℕ} (i : Fin (L - 1))
    (f : ChainConfig L N → ℝ) (τ : ChainConfig L N) :
    (chainTwoSiteHamiltonian i *ᵥ f) τ = f (chainSwapConfig i τ) - f τ := by
  rw [chainTwoSiteHamiltonian_eq_perm_sub_one, sub_mulVec, one_mulVec, Pi.sub_apply,
    chainTwoSitePerm_mulVec_apply]

theorem chainTwoSiteHamiltonian_transpose {L N : ℕ} (i : Fin (L - 1)) :
    (chainTwoSiteHamiltonian (N := N) i)ᵀ = chainTwoSiteHamiltonian i := by
  ext τ σ
  simp only [transpose_apply, chainTwoSiteHamiltonian_eq_perm_sub_one, Matrix.sub_apply,
    Matrix.one_apply, chainTwoSitePerm_apply]
  have hiff : τ = chainSwapConfig i σ ↔ σ = chainSwapConfig i τ :=
    ⟨fun h ↦ by rw [h, chainSwapConfig_involutive], fun h ↦ by rw [h, chainSwapConfig_involutive]⟩
  simp [hiff, eq_comm]

/-- Bulk chain Hamiltonian $H_{\mathrm{bulk}} = \sum_{x=1}^{L-1} \mathcal{H}_{x, x+1}$. -/
def chainBulkHamiltonian (L N : ℕ) : Matrix (ChainConfig L N) (ChainConfig L N) ℝ :=
  ∑ i : Fin (L - 1), chainTwoSiteHamiltonian i

/-- Full integrable $\nu = 1$ open-chain Hamiltonian
$H = H_{\mathrm{left}} + H_{\mathrm{bulk}} + H_{\mathrm{right}}$ (`\eqref{hamiltonian}`). -/
def chainHamiltonian {L N : ℕ} [NeZero L] (α β : Fin N → ℝ) :
    Matrix (ChainConfig L N) (ChainConfig L N) ℝ :=
  chainLeftHamiltonian α + chainBulkHamiltonian L N + chainRightHamiltonian β

private def chainEdge {L : ℕ} (i : Fin (L - 1)) : Sym2 (Fin L) :=
  s(⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩)

private lemma chainEdge_injective {L : ℕ} : Function.Injective (chainEdge (L := L)) := by
  intro i j h
  simp only [chainEdge, Sym2.eq, Sym2.rel_iff'] at h
  rcases h with h | h
  · exact Fin.ext (congrArg (fun p ↦ p.1.1) h)
  · have h1 := congrArg (fun p ↦ p.1.1) h
    have h2 := congrArg (fun p ↦ p.2.1) h
    dsimp at h1 h2; omega

private lemma edgeFinset_chainGraph_eq_image (L : ℕ) :
    (chainGraph L).edgeFinset = univ.image (chainEdge (L := L)) := by
  ext e; induction e using Sym2.ind with
  | _ x y =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, chainGraph_adj_iff,
      mem_image, mem_univ, true_and]
    constructor
    · rintro (hxy | hyx)
      · exact ⟨⟨x.1, by omega⟩, by simp only [chainEdge]; congr 1; ext; exact hxy⟩
      · refine ⟨⟨y.1, by omega⟩, ?_⟩
        rw [Sym2.eq_swap]; simp only [chainEdge]; congr 1; ext; exact hyx
    · rintro ⟨i, hi⟩
      simp only [chainEdge, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq] at hi
      rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

private lemma siteTransfer_singleSiteOccupEquiv {N : ℕ} (A B : Fin N) :
    siteTransfer (singleSiteOccupEquiv N B) A B = singleSiteOccupEquiv N A := by
  have hpos : 0 < singleSiteOccupEquiv N B B := by simp
  ext C; rw [siteTransfer_apply_of_pos hpos, singleSiteOccupEquiv_apply_count,
    singleSiteOccupEquiv_apply_count]
  by_cases hCB : C = B <;> by_cases hCA : C = A <;> subst_vars <;> simp_all

private lemma swapSites_chainConfigEquiv {L N : ℕ} (i : Fin (L - 1)) (σ : ChainConfig L N) :
    swapSites (chainConfigEquiv L N σ) ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩
      (σ ⟨i.1, by omega⟩) (σ ⟨i.1 + 1, by omega⟩) =
      chainConfigEquiv L N (chainSwapConfig i σ) := by
  set x : Fin L := ⟨i.1, by omega⟩
  set y : Fin L := ⟨i.1 + 1, by omega⟩
  have hxy : x ≠ y := fun h ↦ by have := congrArg Fin.val h; dsimp [x, y] at this; omega
  ext z C
  by_cases hzx : z = x
  · subst hzx; rw [swapSites_left _ hxy, chainConfigEquiv_apply, siteTransfer_singleSiteOccupEquiv]
    simp [x, y]
  · by_cases hzy : z = y
    · subst hzy
      rw [swapSites_right _ hxy, chainConfigEquiv_apply, siteTransfer_singleSiteOccupEquiv]
      simp [x, y]
    · rw [swapSites_other _ hzx hzy]
      have hsw : Equiv.swap ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ z = z :=
        Equiv.swap_apply_of_ne_of_ne hzx hzy
      simp [chainSwapConfig_apply, hsw]

/-- **Markov generator bridge** ($H = \mathcal{L}^T$, `\eqref{Hamiltonian-Generator}` and
`\eqref{hamiltonian}`): for $L \ge 2$ and $\sum_A \alpha_A = \sum_A \beta_A = 1$, reindexing
`chainHamiltonian α β` along `chainConfigEquiv L N` equals the transpose of the $\nu = 1$ open
stirring generator matrix. -/
theorem chainHamiltonian_reindex_eq_stirringGeneratorMatrix_transpose {L N : ℕ} [NeZero L]
    (hL : 2 ≤ L) {α β : Fin N → ℝ} (hα : ∑ A : Fin N, α A = 1) (hβ : ∑ A : Fin N, β A = 1) :
    Matrix.reindex (chainConfigEquiv L N) (chainConfigEquiv L N) (chainHamiltonian (L := L) α β) =
      (stirringGeneratorMatrix (ν := 1) (chainGraph L) (chainConductance L)
        (chainBoundaryCoupling L) (chainReservoirRates α β))ᵀ := by
  set e := chainConfigEquiv L N
  rw [← transpose_inj, transpose_transpose]
  suffices hmul : ∀ f : StirringConfig (Fin L) N 1 → ℝ,
      (Matrix.reindex e e (chainHamiltonian (L := L) α β))ᵀ *ᵥ f =
        stirringGeneratorMatrix (ν := 1) (chainGraph L) (chainConductance L)
          (chainBoundaryCoupling L) (chainReservoirRates α β) *ᵥ f by
    ext n m; simpa [mulVec, dotProduct, Pi.single_apply] using congrFun (hmul (Pi.single m 1)) n
  intro f; ext n
  set σ : ChainConfig L N := e.symm n
  rw [(e.apply_symm_apply n).symm, stirringGeneratorMatrix_mulVec_apply,
    stirringGeneratorLinear_apply]
  have hreind : ((Matrix.reindex e e (chainHamiltonian (L := L) α β))ᵀ *ᵥ f) (e σ) =
      ((chainHamiltonian (L := L) α β)ᵀ *ᵥ (f ∘ e)) σ := by
    simp only [mulVec, dotProduct, transpose_apply, reindex_apply, submatrix_apply,
      Equiv.symm_apply_apply, Function.comp_apply]
    exact (e.sum_comp fun m ↦ chainHamiltonian α β (e.symm m) σ * f m).symm.trans (by simp)
  rw [hreind, chainHamiltonian, transpose_add, transpose_add, add_mulVec, add_mulVec,
    Pi.add_apply, Pi.add_apply]
  have hbulk : ((chainBulkHamiltonian L N)ᵀ *ᵥ (f ∘ e)) σ =
      ∑ ed ∈ (chainGraph L).edgeFinset,
        chainConductance L ed * sym2EdgeGeneratorLinear ed f (e σ) := by
    rw [edgeFinset_chainGraph_eq_image, sum_image (fun _ _ _ _ h ↦ chainEdge_injective h),
      chainBulkHamiltonian, transpose_sum, sum_mulVec]
    simp only [Finset.sum_apply]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [chainTwoSiteHamiltonian_transpose, chainTwoSiteHamiltonian_mulVec_apply,
      chainConductance_apply, one_mul]
    simp only [chainEdge, sym2EdgeGeneratorLinear_mk, edgeGeneratorLinear_apply,
      Function.comp_apply]
    set x : Fin L := ⟨i.1, by omega⟩
    set y : Fin L := ⟨i.1 + 1, by omega⟩
    rw [sum_eq_single (σ x)]
    · rw [sum_eq_single (σ y)]
      · have hsw := swapSites_chainConfigEquiv i σ
        change swapSites (e σ) x y (σ x) (σ y) = e (chainSwapConfig i σ) at hsw
        rw [hsw]; simp [e]
      · intro B _ hB
        have h0 : (e σ y B : ℝ) = 0 := by simp [e, hB]
        rw [h0]; ring
      · simp
    · intro A _ hA
      have h0 : (e σ x A : ℝ) = 0 := by simp [e, hA]
      exact sum_eq_zero fun _ _ ↦ by rw [h0]; ring
    · simp
  have hsite_eval : ∀ (x : Fin L) (γ : Fin N → ℝ), ∑ A : Fin N, γ A = 1 →
      chainReservoirRates α β x = γ →
      (((chainSiteOp x (boundarySiteMatrix γ))ᵀ *ᵥ (f ∘ e)) σ) =
        siteGeneratorLinear (chainReservoirRates α β) x f (e σ) := by
    intro x γ hγ hrate
    rw [chainSiteOp_transpose, chainSiteOp_mulVec_apply, siteGeneratorLinear_apply]
    have hrepl : ∀ A : Fin N, replaceSite (e σ) x A (σ x) = e (Function.update σ x A) := by
      intro A; ext z C; by_cases hzx : z = x
      · subst hzx; simp [e, siteTransfer_singleSiteOccupEquiv]
      · simp [e, hzx]
    have hsumB : ∀ A : Fin N,
        (∑ B : Fin N, chainReservoirRates α β x A * (e σ x B : ℝ) *
          (f (replaceSite (e σ) x A B) - f (e σ))) =
          γ A * (f (e (Function.update σ x A)) - f (e σ)) := by
      intro A; rw [sum_eq_single (σ x)]
      · rw [congrFun hrate A, hrepl A]; simp [e]
      · intro B _ hB
        have h0 : (e σ x B : ℝ) = 0 := by simp [e, hB]
        rw [h0]; ring
      · simp
    simp_rw [hsumB, mul_sub]
    rw [sum_sub_distrib, ← sum_mul, hγ, one_mul]
    simp only [transpose_apply, boundarySiteMatrix_apply, Function.comp_apply, sub_mul]
    rw [sum_sub_distrib]
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte,
      Function.update_eq_self]
  set x0 : Fin L := ⟨0, NeZero.pos L⟩
  set xL : Fin L := ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩
  have hxL_val : xL.1 = L - 1 := rfl
  have hx0L : x0 ≠ xL := fun h ↦ by have := congrArg Fin.val h; dsimp [x0, xL] at this; omega
  have hsite_sum : (∑ x : Fin L,
      chainBoundaryCoupling L x * siteGeneratorLinear (chainReservoirRates α β) x f (e σ)) =
      siteGeneratorLinear (chainReservoirRates α β) x0 f (e σ) +
        siteGeneratorLinear (chainReservoirRates α β) xL f (e σ) := by
    rw [← add_sum_erase univ _ (mem_univ x0),
      ← add_sum_erase (univ.erase x0) _ (mem_erase.mpr ⟨hx0L.symm, mem_univ xL⟩)]
    have h0 : chainBoundaryCoupling L x0 = 1 := by simp [x0]
    have hL1 : chainBoundaryCoupling L xL = 1 := by
      rw [chainBoundaryCoupling_apply, hxL_val]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr (by omega)) h
    have hmid : ∑ x ∈ (univ.erase x0).erase xL,
        chainBoundaryCoupling L x *
          siteGeneratorLinear (chainReservoirRates α β) x f (e σ) = 0 := by
      refine sum_eq_zero fun x hx ↦ ?_
      have hneL : x ≠ xL := (mem_erase.mp hx).1
      have hne0 : x ≠ x0 := (mem_erase.mp (mem_of_mem_erase hx)).1
      have hv0 : x.1 ≠ 0 := fun hv ↦ hne0 (Fin.ext hv)
      have hvL : x.1 + 1 ≠ L := fun hv ↦ hneL (Fin.ext (by rw [hxL_val]; omega))
      simp [chainBoundaryCoupling_apply, hv0, hvL]
    rw [h0, hL1, hmid, one_mul, one_mul, add_zero]
  have hr0 : chainReservoirRates α β x0 = α := by ext A; simp [x0]
  have hrL : chainReservoirRates α β xL = β := by
    ext A
    rw [chainReservoirRates_apply, hxL_val,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
  rw [hbulk, hsite_sum, chainLeftHamiltonian, chainRightHamiltonian,
    hsite_eval x0 α hα hr0, hsite_eval xL β hβ hrL]
  ring

/-! ### 4. Similarity transformations $S_1, S_2, S$ and transformed Hamiltonians $H', H''$ -/

private lemma exp_eq_one_add_of_sq_eq_zero {S : Type*} [Fintype S] [DecidableEq S]
    {A : Matrix S S ℝ} (hA : A ^ 2 = 0) : NormedSpace.exp A = 1 + A := by
  rw [congrFun (NormedSpace.exp_eq_tsum ℝ) A, tsum_eq_sum (s := range 2)]
  · simp [sum_range_succ]
  · intro n hn; rw [mem_range, not_lt] at hn
    rw [show n = 2 + (n - 2) by omega, pow_add, hA, zero_mul, smul_zero]

/-- Nilpotency $(\sum_{a=1}^{N-1} e_{Na})^2 = 0$ of the generator of $\mathcal{S}_1$. -/
theorem sq_sum_fundGlGen_hole_species_eq_zero (N : ℕ) [NeZero N] :
    (∑ a : Fin (N - 1), fundGlGen (holeIdx N) (speciesIdx a)) ^ 2 = 0 := by
  rw [sq, sum_mul]; refine sum_eq_zero fun _ _ ↦ ?_
  rw [mul_sum]; exact sum_eq_zero fun _ _ ↦ by simp [speciesIdx_ne_holeIdx]

/-- Matrix exponential identity $\exp(\sum_{a=1}^{N-1} e_{Na}) = \mathbbm{1} +
\sum_{a=1}^{N-1} e_{Na}$ (`\eqref{S1Gen}`). -/
theorem exp_sum_fundGlGen_hole_species (N : ℕ) [NeZero N] :
    NormedSpace.exp (∑ a : Fin (N - 1), fundGlGen (holeIdx N) (speciesIdx a)) =
      1 + ∑ a : Fin (N - 1), fundGlGen (holeIdx N) (speciesIdx a) :=
  exp_eq_one_add_of_sq_eq_zero (sq_sum_fundGlGen_hole_species_eq_zero N)

/-- Single-site similarity matrix $\mathcal{S}_1 := \exp(\sum_{a=1}^{N-1} e_{Na})$
(`\eqref{S1Gen}`). -/
noncomputable def siteS1 (N : ℕ) [NeZero N] : Matrix (Fin N) (Fin N) ℝ :=
  NormedSpace.exp (∑ a : Fin (N - 1), fundGlGen (holeIdx N) (speciesIdx a))

/-- Single-site inverse similarity matrix $\mathcal{S}_1^{-1} := \exp(-\sum_{a=1}^{N-1} e_{Na})$
(`\eqref{S1-L1}`). -/
noncomputable def siteS1Inv (N : ℕ) [NeZero N] : Matrix (Fin N) (Fin N) ℝ :=
  NormedSpace.exp (-∑ a : Fin (N - 1), fundGlGen (holeIdx N) (speciesIdx a))

theorem siteS1_eq (N : ℕ) [NeZero N] :
    siteS1 N = 1 + ∑ a : Fin (N - 1), fundGlGen (holeIdx N) (speciesIdx a) :=
  exp_sum_fundGlGen_hole_species N

theorem siteS1Inv_eq (N : ℕ) [NeZero N] :
    siteS1Inv N = 1 - ∑ a : Fin (N - 1), fundGlGen (holeIdx N) (speciesIdx a) := by
  have hsq : (-∑ a : Fin (N - 1), fundGlGen (holeIdx N) (speciesIdx a)) ^ 2 = 0 := by
    rw [neg_sq, sq_sum_fundGlGen_hole_species_eq_zero]
  rw [siteS1Inv, exp_eq_one_add_of_sq_eq_zero hsq, sub_eq_add_neg]

@[simp, grind =]
theorem siteS1_apply (N : ℕ) [NeZero N] (A B : Fin N) :
    siteS1 N A B = if A = B ∨ A = holeIdx N then 1 else 0 := by
  rw [siteS1_eq]; simp only [Matrix.add_apply, Matrix.one_apply, Matrix.sum_apply, fundGlGen_apply]
  rcases eq_speciesIdx_or_eq_holeIdx B with ⟨b, rfl⟩ | rfl <;>
    by_cases hA : A = holeIdx N <;>
    simp [hA, Ne.symm, holeIdx_ne_speciesIdx, speciesIdx_injective.eq_iff]

@[simp, grind =]
theorem siteS1Inv_apply (N : ℕ) [NeZero N] (A B : Fin N) :
    siteS1Inv N A B = (if A = B then 1 else 0) -
      (if A = holeIdx N then 1 else 0) *
        ∑ a : Fin (N - 1), if B = speciesIdx a then 1 else 0 := by
  rw [siteS1Inv_eq]
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.sum_apply, fundGlGen_apply]
  congr 1; by_cases hA : A = holeIdx N
  · subst hA; simp [eq_comm]
  · simp [hA, Ne.symm hA]

@[simp]
theorem siteS1_mul_siteS1Inv (N : ℕ) [NeZero N] : siteS1 N * siteS1Inv N = 1 := by
  rw [siteS1_eq, siteS1Inv_eq]
  set X := ∑ a : Fin (N - 1), fundGlGen (holeIdx N) (speciesIdx a)
  calc (1 + X) * (1 - X) = 1 - X ^ 2 := by noncomm_ring
    _ = 1 := by rw [sq_sum_fundGlGen_hole_species_eq_zero, sub_zero]

@[simp]
theorem siteS1Inv_mul_siteS1 (N : ℕ) [NeZero N] : siteS1Inv N * siteS1 N = 1 := by
  rw [siteS1_eq, siteS1Inv_eq]
  set X := ∑ a : Fin (N - 1), fundGlGen (holeIdx N) (speciesIdx a)
  calc (1 - X) * (1 + X) = 1 - X ^ 2 := by noncomm_ring
    _ = 1 := by rw [sq_sum_fundGlGen_hole_species_eq_zero, sub_zero]

/-- Whole-chain similarity transformation $S_1 = \prod_{x=1}^L \mathcal{S}_1^x$
(`\eqref{S1-Whole}`). -/
noncomputable def chainS1 (L N : ℕ) [NeZero N] : Matrix (ChainConfig L N) (ChainConfig L N) ℝ :=
  (List.ofFn fun x : Fin L ↦ chainSiteOp x (siteS1 N)).prod

/-- Whole-chain inverse similarity transformation $S_1^{-1} = \prod_{x=1}^L (\mathcal{S}_1^x)^{-1}$
(`\eqref{Tensor-S1}`). -/
noncomputable def chainS1Inv (L N : ℕ) [NeZero N] : Matrix (ChainConfig L N) (ChainConfig L N) ℝ :=
  (List.ofFn fun x : Fin L ↦ chainSiteOp x (siteS1Inv N)).prod

/-- Explicit tensor-product entry formula for $S_1$. -/
theorem chainS1_apply (L N : ℕ) [NeZero N] (τ σ : ChainConfig L N) :
    chainS1 L N τ σ = ∏ x : Fin L, if τ x = σ x ∨ τ x = holeIdx N then 1 else 0 := by
  rw [chainS1, prod_chainSiteOp_apply]; simp

/-- Explicit tensor-product entry formula for $S_1^{-1}$ (`\eqref{Tensor-S1}`). -/
theorem chainS1Inv_apply (L N : ℕ) [NeZero N] (τ σ : ChainConfig L N) :
    chainS1Inv L N τ σ = ∏ x : Fin L,
      ((if τ x = σ x then 1 else 0) -
        (if τ x = holeIdx N then 1 else 0) *
          ∑ a : Fin (N - 1), if σ x = speciesIdx a then 1 else 0) := by
  rw [chainS1Inv, prod_chainSiteOp_apply]; simp

@[simp]
theorem chainS1_mul_chainS1Inv (L N : ℕ) [NeZero N] : chainS1 L N * chainS1Inv L N = 1 := by
  rw [chainS1, chainS1Inv, prod_ofFn_chainSiteOp_eq, prod_ofFn_chainSiteOp_eq, chainProdOp_mul]
  simp [chainProdOp_one]

@[simp]
theorem chainS1Inv_mul_chainS1 (L N : ℕ) [NeZero N] : chainS1Inv L N * chainS1 L N = 1 := by
  rw [chainS1, chainS1Inv, prod_ofFn_chainSiteOp_eq, prod_ofFn_chainSiteOp_eq, chainProdOp_mul]
  simp [chainProdOp_one]

/-- Left boundary Hamiltonian $H'_{\mathrm{left}} = \sum_{a=1}^{N-1} (\alpha_a e_{aN}^1 - e_{aa}^1)$
after $S_1$ (`\eqref{eq:Hprimes}`). -/
def chainHPrimeLeft {L N : ℕ} [NeZero L] [NeZero N] (α : Fin N → ℝ) :
    Matrix (ChainConfig L N) (ChainConfig L N) ℝ :=
  ∑ a : Fin (N - 1),
    (α (speciesIdx a) • chainGlGen ⟨0, NeZero.pos L⟩ (speciesIdx a) (holeIdx N) -
      chainGlGen ⟨0, NeZero.pos L⟩ (speciesIdx a) (speciesIdx a))

/-- Right boundary Hamiltonian $H'_{\mathrm{right}} = \sum_{a=1}^{N-1} (\beta_a e_{aN}^L -
e_{aa}^L)$ after $S_1$ (`\eqref{eq:Hprimes}`). -/
def chainHPrimeRight {L N : ℕ} [NeZero L] [NeZero N] (β : Fin N → ℝ) :
    Matrix (ChainConfig L N) (ChainConfig L N) ℝ :=
  ∑ a : Fin (N - 1),
    (β (speciesIdx a) •
        chainGlGen ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ (speciesIdx a) (holeIdx N) -
      chainGlGen ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ (speciesIdx a) (speciesIdx a))

/-- First similarity-transformed Hamiltonian $H' = H'_{\mathrm{left}} + H_{\mathrm{bulk}} +
H'_{\mathrm{right}}$ (`\eqref{hatHamiltonian}`). -/
def chainHPrime {L N : ℕ} [NeZero L] [NeZero N] (α β : Fin N → ℝ) :
    Matrix (ChainConfig L N) (ChainConfig L N) ℝ :=
  chainHPrimeLeft α + chainBulkHamiltonian L N + chainHPrimeRight β

private lemma conj_uniform_chainBulkHamiltonian {L N : ℕ} {U V : Matrix (Fin N) (Fin N) ℝ}
    (hUV : U * V = 1) :
    (List.ofFn fun x : Fin L ↦ chainSiteOp x U).prod * chainBulkHamiltonian L N *
      (List.ofFn fun x : Fin L ↦ chainSiteOp x V).prod = chainBulkHamiltonian L N := by
  set P := (List.ofFn fun x : Fin L ↦ chainSiteOp x U).prod
  set Q := (List.ofFn fun x : Fin L ↦ chainSiteOp x V).prod
  have hPQ : P * Q = 1 := by
    simp only [P, Q, prod_ofFn_chainSiteOp_eq, chainProdOp_mul, hUV, chainProdOp_one]
  have hcomm : ∀ i : Fin (L - 1), P * chainTwoSitePerm i = chainTwoSitePerm i * P := by
    intro i; ext τ σ
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [chainTwoSitePerm_apply]
    have h1 : (∑ η : ChainConfig L N, P τ η * if σ = chainSwapConfig i η then 1 else 0) =
        P τ (chainSwapConfig i σ) := by
      rw [sum_eq_single (chainSwapConfig i σ)]
      · simp
      · intro η _ hne
        have hne' : σ ≠ chainSwapConfig i η := fun h ↦ hne (by rw [h, chainSwapConfig_involutive])
        simp [hne']
      · simp
    have h2 : (∑ η : ChainConfig L N, (if η = chainSwapConfig i τ then 1 else 0) * P η σ) =
        P (chainSwapConfig i τ) σ := by simp
    rw [h1, h2]; simp only [P, prod_chainSiteOp_apply, chainSwapConfig_apply]
    let π := Equiv.swap (⟨i.1, by omega⟩ : Fin L) ⟨i.1 + 1, by omega⟩
    simpa [π] using (Equiv.prod_comp π fun x ↦ U (τ x) (σ (π x))).symm
  rw [chainBulkHamiltonian, Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [chainTwoSiteHamiltonian_eq_perm_sub_one, Matrix.mul_sub, Matrix.sub_mul, hcomm i,
    Matrix.mul_assoc, hPQ, Matrix.mul_one, Matrix.mul_one, hPQ]

private lemma siteS1_mul_boundarySiteMatrix_mul_siteS1Inv {N : ℕ} [NeZero N] {γ : Fin N → ℝ}
    (hγ : ∑ A : Fin N, γ A = 1) :
    siteS1 N * boundarySiteMatrix γ * siteS1Inv N =
      ∑ a : Fin (N - 1),
        (γ (speciesIdx a) • fundGlGen (speciesIdx a) (holeIdx N) -
          fundGlGen (speciesIdx a) (speciesIdx a)) := by
  set R : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun A _ ↦ γ A
  have hbnd : boundarySiteMatrix γ = R - 1 := by ext A B; simp [R, Matrix.one_apply]
  have hR_inv : R * siteS1Inv N = ∑ A : Fin N, γ A • fundGlGen A (holeIdx N) := by
    ext A D; rw [siteS1Inv_eq, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_sum]
    simp only [R, Matrix.sum_apply, Matrix.smul_apply, of_apply, Matrix.mul_apply, fundGlGen_apply,
      smul_eq_mul]
    rcases eq_speciesIdx_or_eq_holeIdx D with ⟨d, rfl⟩ | rfl
    · have h1 : ∑ a : Fin (N - 1), ∑ B : Fin N,
          γ A * (if holeIdx N = B ∧ speciesIdx a = speciesIdx d then (1 : ℝ) else 0) = γ A := by
        rw [sum_eq_single d]
        · rw [sum_eq_single (holeIdx N)]
          · simp
          · intro B _ hB; simp [hB.symm]
          · simp
        · intro a _ had; exact sum_eq_zero fun B _ ↦ by simp [speciesIdx_injective.eq_iff, had]
        · simp
      rw [h1, sub_self]; symm; exact sum_eq_zero fun B _ ↦ by simp
    · have h0 : ∑ a : Fin (N - 1), ∑ B : Fin N,
          γ A * (if holeIdx N = B ∧ speciesIdx a = holeIdx N then (1 : ℝ) else 0) = 0 :=
        sum_eq_zero fun a _ ↦ sum_eq_zero fun B _ ↦ by simp
      rw [h0, sub_zero, sum_eq_single A]
      · simp
      · intro B _ hB; simp [hB]
      · simp
  rw [hbnd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, siteS1_mul_siteS1Inv, Matrix.mul_assoc,
    hR_inv, siteS1_eq, Matrix.add_mul, Matrix.one_mul]
  have hprod : (∑ a : Fin (N - 1), fundGlGen (holeIdx N) (speciesIdx a)) *
      (∑ A : Fin N, γ A • fundGlGen A (holeIdx N)) =
      (∑ a : Fin (N - 1), γ (speciesIdx a)) • fundGlGen (holeIdx N) (holeIdx N) := by
    rw [sum_mul, sum_smul]; refine sum_congr rfl fun a _ ↦ ?_
    rw [mul_sum, sum_eq_single (speciesIdx a)]
    · simp [Algebra.mul_smul_comm]
    · intro A _ hA; simp [Algebra.mul_smul_comm, hA.symm]
    · simp
  have hsumA : ∑ A : Fin N, γ A • fundGlGen A (holeIdx N) =
      (∑ a : Fin (N - 1), γ (speciesIdx a) • fundGlGen (speciesIdx a) (holeIdx N)) +
        γ (holeIdx N) • fundGlGen (holeIdx N) (holeIdx N) :=
    sum_fin_eq_sum_speciesIdx_add_holeIdx _
  have h1_decomp : (1 : Matrix (Fin N) (Fin N) ℝ) =
      (∑ a : Fin (N - 1), fundGlGen (speciesIdx a) (speciesIdx a)) +
        fundGlGen (holeIdx N) (holeIdx N) := by
    rw [← sum_diag_fundGlGen, sum_fin_eq_sum_speciesIdx_add_holeIdx]
  have hγ_decomp : (∑ a : Fin (N - 1), γ (speciesIdx a)) + γ (holeIdx N) = 1 := by
    rwa [← sum_fin_eq_sum_speciesIdx_add_holeIdx]
  rw [hprod, hsumA]
  calc ((∑ a, γ (speciesIdx a) • fundGlGen (speciesIdx a) (holeIdx N)) +
        γ (holeIdx N) • fundGlGen (holeIdx N) (holeIdx N) +
        (∑ a, γ (speciesIdx a)) • fundGlGen (holeIdx N) (holeIdx N)) - 1
      = (∑ a, γ (speciesIdx a) • fundGlGen (speciesIdx a) (holeIdx N)) +
          ((∑ a, γ (speciesIdx a)) + γ (holeIdx N)) • fundGlGen (holeIdx N) (holeIdx N) - 1 := by
        rw [add_smul]; abel
    _ = ∑ a, (γ (speciesIdx a) • fundGlGen (speciesIdx a) (holeIdx N) -
          fundGlGen (speciesIdx a) (speciesIdx a)) := by
        rw [hγ_decomp, one_smul, h1_decomp, sum_sub_distrib]; abel

/-- **First similarity transformation** (`\eqref{similarV}`): $S_1 H S_1^{-1} = H'$ whenever
$\sum_{A=1}^N \alpha_A = 1$ and $\sum_{A=1}^N \beta_A = 1$. -/
theorem chainS1_mul_chainHamiltonian_mul_chainS1Inv {L N : ℕ} [NeZero L] [NeZero N]
    {α β : Fin N → ℝ} (hα : ∑ A : Fin N, α A = 1) (hβ : ∑ A : Fin N, β A = 1) :
    chainS1 L N * chainHamiltonian α β * chainS1Inv L N = chainHPrime α β := by
  rw [chainHamiltonian, chainHPrime, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul,
    Matrix.add_mul]
  congr 1
  · congr 1
    · rw [chainS1, chainS1Inv, chainLeftHamiltonian,
        conj_prod_chainSiteOp_single (fun _ ↦ siteS1_mul_siteS1Inv N),
        siteS1_mul_boundarySiteMatrix_mul_siteS1Inv hα, chainSiteOp_sum, chainHPrimeLeft]
      refine sum_congr rfl fun _ _ ↦ ?_
      rw [chainSiteOp_sub, chainSiteOp_smul, chainGlGen, chainGlGen]
    · exact conj_uniform_chainBulkHamiltonian (siteS1_mul_siteS1Inv N)
  · rw [chainS1, chainS1Inv, chainRightHamiltonian,
      conj_prod_chainSiteOp_single (fun _ ↦ siteS1_mul_siteS1Inv N),
      siteS1_mul_boundarySiteMatrix_mul_siteS1Inv hβ, chainSiteOp_sum, chainHPrimeRight]
    refine sum_congr rfl fun _ _ ↦ ?_
    rw [chainSiteOp_sub, chainSiteOp_smul, chainGlGen, chainGlGen]

/-- Nilpotency $(\sum_{a=1}^{N-1} \beta_a e_{aN})^2 = 0$ of the generator of $\mathcal{S}_2$. -/
theorem sq_sum_beta_fundGlGen_species_hole_eq_zero {N : ℕ} [NeZero N] (β : Fin N → ℝ) :
    (∑ a : Fin (N - 1), β (speciesIdx a) • fundGlGen (speciesIdx a) (holeIdx N)) ^ 2 = 0 := by
  rw [sq, sum_mul]; refine sum_eq_zero fun _ _ ↦ ?_
  rw [mul_sum]; exact sum_eq_zero fun _ _ ↦ by simp [holeIdx_ne_speciesIdx]

/-- Matrix exponential identity $\exp(-\sum_{a=1}^{N-1} \beta_a e_{aN}) = \mathbbm{1} -
\sum_{a=1}^{N-1} \beta_a e_{aN}$ (`\eqref{S2Gen}`). -/
theorem exp_neg_sum_beta_fundGlGen_species_hole {N : ℕ} [NeZero N] (β : Fin N → ℝ) :
    NormedSpace.exp (-∑ a : Fin (N - 1), β (speciesIdx a) • fundGlGen (speciesIdx a) (holeIdx N)) =
      1 - ∑ a : Fin (N - 1), β (speciesIdx a) • fundGlGen (speciesIdx a) (holeIdx N) := by
  have hsq :
      (-∑ a : Fin (N - 1), β (speciesIdx a) • fundGlGen (speciesIdx a) (holeIdx N)) ^ 2 = 0 := by
    rw [neg_sq, sq_sum_beta_fundGlGen_species_hole_eq_zero]
  rw [exp_eq_one_add_of_sq_eq_zero hsq, sub_eq_add_neg]

/-- Single-site similarity matrix $\mathcal{S}_2 := \exp(-\sum_{a=1}^{N-1} \beta_a e_{aN})$
(`\eqref{S2Gen}`). -/
noncomputable def siteS2 {N : ℕ} [NeZero N] (β : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  NormedSpace.exp (-∑ a : Fin (N - 1), β (speciesIdx a) • fundGlGen (speciesIdx a) (holeIdx N))

/-- Single-site inverse similarity matrix
$\mathcal{S}_2^{-1} := \exp(\sum_{a=1}^{N-1} \beta_a e_{aN})$. -/
noncomputable def siteS2Inv {N : ℕ} [NeZero N] (β : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  NormedSpace.exp (∑ a : Fin (N - 1), β (speciesIdx a) • fundGlGen (speciesIdx a) (holeIdx N))

theorem siteS2_eq {N : ℕ} [NeZero N] (β : Fin N → ℝ) :
    siteS2 β = 1 - ∑ a : Fin (N - 1), β (speciesIdx a) • fundGlGen (speciesIdx a) (holeIdx N) :=
  exp_neg_sum_beta_fundGlGen_species_hole β

theorem siteS2Inv_eq {N : ℕ} [NeZero N] (β : Fin N → ℝ) :
    siteS2Inv β = 1 + ∑ a : Fin (N - 1), β (speciesIdx a) • fundGlGen (speciesIdx a) (holeIdx N) :=
  exp_eq_one_add_of_sq_eq_zero (sq_sum_beta_fundGlGen_species_hole_eq_zero β)

@[simp, grind =]
theorem siteS2_apply {N : ℕ} [NeZero N] (β : Fin N → ℝ) (A B : Fin N) :
    siteS2 β A B =
      (if A = B then 1 else 0) - if B = holeIdx N ∧ A ≠ holeIdx N then β A else 0 := by
  rw [siteS2_eq]
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.sum_apply, Matrix.smul_apply,
    fundGlGen_apply, smul_eq_mul]
  congr 1; rcases eq_speciesIdx_or_eq_holeIdx A with ⟨a, rfl⟩ | rfl
  · by_cases hB : B = holeIdx N
    · subst hB; simp [speciesIdx_ne_holeIdx, speciesIdx_injective.eq_iff]
    · simp [hB, Ne.symm hB]
  · simp [speciesIdx_ne_holeIdx]

@[simp, grind =]
theorem siteS2Inv_apply {N : ℕ} [NeZero N] (β : Fin N → ℝ) (A B : Fin N) :
    siteS2Inv β A B = (if A = B then 1 else 0) +
      (if B = holeIdx N then 1 else 0) * β A * (1 - if A = holeIdx N then 1 else 0) := by
  rw [siteS2Inv_eq]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.sum_apply, Matrix.smul_apply,
    fundGlGen_apply, smul_eq_mul]
  congr 1; rcases eq_speciesIdx_or_eq_holeIdx A with ⟨a, rfl⟩ | rfl
  · by_cases hB : B = holeIdx N
    · subst hB; simp [speciesIdx_ne_holeIdx, speciesIdx_injective.eq_iff]
    · simp [hB, Ne.symm hB]
  · simp [speciesIdx_ne_holeIdx]

@[simp]
theorem siteS2_mul_siteS2Inv {N : ℕ} [NeZero N] (β : Fin N → ℝ) : siteS2 β * siteS2Inv β = 1 := by
  rw [siteS2_eq, siteS2Inv_eq]
  set Y := ∑ a : Fin (N - 1), β (speciesIdx a) • fundGlGen (speciesIdx a) (holeIdx N)
  calc (1 - Y) * (1 + Y) = 1 - Y ^ 2 := by noncomm_ring
    _ = 1 := by rw [sq_sum_beta_fundGlGen_species_hole_eq_zero, sub_zero]

@[simp]
theorem siteS2Inv_mul_siteS2 {N : ℕ} [NeZero N] (β : Fin N → ℝ) : siteS2Inv β * siteS2 β = 1 := by
  rw [siteS2_eq, siteS2Inv_eq]
  set Y := ∑ a : Fin (N - 1), β (speciesIdx a) • fundGlGen (speciesIdx a) (holeIdx N)
  calc (1 + Y) * (1 - Y) = 1 - Y ^ 2 := by noncomm_ring
    _ = 1 := by rw [sq_sum_beta_fundGlGen_species_hole_eq_zero, sub_zero]

/-- Whole-chain similarity transformation $S_2 = \prod_{x=1}^L \mathcal{S}_2^x$
(`\eqref{S2-Whole}`). -/
noncomputable def chainS2 (L : ℕ) {N : ℕ} [NeZero N] (β : Fin N → ℝ) :
    Matrix (ChainConfig L N) (ChainConfig L N) ℝ :=
  (List.ofFn fun x : Fin L ↦ chainSiteOp x (siteS2 β)).prod

/-- Whole-chain inverse similarity transformation $S_2^{-1} = \prod_{x=1}^L (\mathcal{S}_2^x)^{-1}$
(`\eqref{goodTP-S2}`). -/
noncomputable def chainS2Inv (L : ℕ) {N : ℕ} [NeZero N] (β : Fin N → ℝ) :
    Matrix (ChainConfig L N) (ChainConfig L N) ℝ :=
  (List.ofFn fun x : Fin L ↦ chainSiteOp x (siteS2Inv β)).prod

/-- Explicit tensor-product entry formula for $S_2^{-1}$ (`\eqref{goodTP-S2}`). -/
theorem chainS2Inv_apply (L : ℕ) {N : ℕ} [NeZero N] (β : Fin N → ℝ) (τ σ : ChainConfig L N) :
    chainS2Inv L β τ σ = ∏ x : Fin L,
      ((if τ x = σ x then 1 else 0) +
        (if σ x = holeIdx N then 1 else 0) * β (τ x) *
          (1 - if τ x = holeIdx N then 1 else 0)) := by
  rw [chainS2Inv, prod_chainSiteOp_apply]; simp

@[simp]
theorem chainS2_mul_chainS2Inv (L : ℕ) {N : ℕ} [NeZero N] (β : Fin N → ℝ) :
    chainS2 L β * chainS2Inv L β = 1 := by
  rw [chainS2, chainS2Inv, prod_ofFn_chainSiteOp_eq, prod_ofFn_chainSiteOp_eq, chainProdOp_mul]
  simp [chainProdOp_one]

@[simp]
theorem chainS2Inv_mul_chainS2 (L : ℕ) {N : ℕ} [NeZero N] (β : Fin N → ℝ) :
    chainS2Inv L β * chainS2 L β = 1 := by
  rw [chainS2, chainS2Inv, prod_ofFn_chainSiteOp_eq, prod_ofFn_chainSiteOp_eq, chainProdOp_mul]
  simp [chainProdOp_one]

/-- Left boundary Hamiltonian
$H''_{\mathrm{left}} = e_{NN}^1 - \mathbbm{1} + \sum_{a=1}^{N-1} (\alpha_a - \beta_a) e_{aN}^1$
after $S_2$ (`\eqref{tri-diag-boundaryHamiltonians}`). -/
def chainHDoublePrimeLeft {L N : ℕ} [NeZero L] [NeZero N] (α β : Fin N → ℝ) :
    Matrix (ChainConfig L N) (ChainConfig L N) ℝ :=
  chainGlGen ⟨0, NeZero.pos L⟩ (holeIdx N) (holeIdx N) - 1 +
    ∑ a : Fin (N - 1),
      (α (speciesIdx a) - β (speciesIdx a)) •
        chainGlGen ⟨0, NeZero.pos L⟩ (speciesIdx a) (holeIdx N)

/-- Diagonal right boundary Hamiltonian $H''_{\mathrm{right}} = e_{NN}^L - \mathbbm{1}$ after
$S_2$ (`\eqref{tri-diag-boundaryHamiltonians}`). -/
def chainHDoublePrimeRight (L N : ℕ) [NeZero L] [NeZero N] :
    Matrix (ChainConfig L N) (ChainConfig L N) ℝ :=
  chainGlGen ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ (holeIdx N) (holeIdx N) - 1

/-- Doubly similarity-transformed Hamiltonian
$H'' = H''_{\mathrm{left}} + H_{\mathrm{bulk}} + H''_{\mathrm{right}}$ (`\eqref{HSecond}`). -/
def chainHDoublePrime {L N : ℕ} [NeZero L] [NeZero N] (α β : Fin N → ℝ) :
    Matrix (ChainConfig L N) (ChainConfig L N) ℝ :=
  chainHDoublePrimeLeft α β + chainBulkHamiltonian L N + chainHDoublePrimeRight L N

private lemma siteS2_mul_hPrimeSite_mul_siteS2Inv {N : ℕ} [NeZero N] (γ β : Fin N → ℝ) :
    siteS2 β *
      (∑ a : Fin (N - 1),
        (γ (speciesIdx a) • fundGlGen (speciesIdx a) (holeIdx N) -
          fundGlGen (speciesIdx a) (speciesIdx a))) * siteS2Inv β =
      fundGlGen (holeIdx N) (holeIdx N) - 1 +
        ∑ a : Fin (N - 1),
          (γ (speciesIdx a) - β (speciesIdx a)) • fundGlGen (speciesIdx a) (holeIdx N) := by
  rw [siteS2_eq, siteS2Inv_eq]
  set B := ∑ c : Fin (N - 1), β (speciesIdx c) • fundGlGen (speciesIdx c) (holeIdx N)
  have hterm : ∀ a : Fin (N - 1),
      (1 - B) *
        (γ (speciesIdx a) • fundGlGen (speciesIdx a) (holeIdx N) -
          fundGlGen (speciesIdx a) (speciesIdx a)) * (1 + B) =
        -fundGlGen (speciesIdx a) (speciesIdx a) +
          (γ (speciesIdx a) - β (speciesIdx a)) • fundGlGen (speciesIdx a) (holeIdx N) := by
    intro a
    have hBe_aN : B * fundGlGen (speciesIdx a) (holeIdx N) = 0 := by
      simp [B, sum_mul, Algebra.smul_mul_assoc, holeIdx_ne_speciesIdx]
    have he_aNB : fundGlGen (speciesIdx a) (holeIdx N) * B = 0 := by
      simp [B, mul_sum, Algebra.mul_smul_comm, holeIdx_ne_speciesIdx]
    have hBe_aa : B * fundGlGen (speciesIdx a) (speciesIdx a) = 0 := by
      simp [B, sum_mul, Algebra.smul_mul_assoc, holeIdx_ne_speciesIdx]
    have he_aaB : fundGlGen (speciesIdx a) (speciesIdx a) * B =
        β (speciesIdx a) • fundGlGen (speciesIdx a) (holeIdx N) := by
      simp [B, mul_sum, Algebra.mul_smul_comm, speciesIdx_injective.eq_iff]
    rw [Matrix.mul_sub, Matrix.sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      Matrix.sub_mul, Matrix.one_mul, hBe_aN, sub_zero, Matrix.mul_add, Matrix.mul_one, he_aNB,
      add_zero, Matrix.sub_mul, Matrix.one_mul, hBe_aa, sub_zero, Matrix.mul_add, Matrix.mul_one,
      he_aaB, sub_smul]
    abel
  rw [Matrix.mul_sum, Matrix.sum_mul]; simp_rw [hterm, sum_add_distrib, sum_neg_distrib]
  congr 1
  have hdiag : (1 : Matrix (Fin N) (Fin N) ℝ) =
      (∑ a : Fin (N - 1), fundGlGen (speciesIdx a) (speciesIdx a)) +
        fundGlGen (holeIdx N) (holeIdx N) := by
    rw [← sum_diag_fundGlGen, sum_fin_eq_sum_speciesIdx_add_holeIdx]
  rw [hdiag]; abel

/-- **Second similarity transformation** (`\eqref{HSecond}`,
`\eqref{tri-diag-boundaryHamiltonians}`): $S_2 H' S_2^{-1} = H''$. -/
theorem chainS2_mul_chainHPrime_mul_chainS2Inv {L N : ℕ} [NeZero L] [NeZero N]
    (α β : Fin N → ℝ) :
    chainS2 L β * chainHPrime α β * chainS2Inv L β = chainHDoublePrime α β := by
  rw [chainHPrime, chainHDoublePrime, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul,
    Matrix.add_mul]
  have hlift : ∀ (x : Fin L) (γ : Fin N → ℝ),
      (∑ a : Fin (N - 1),
        (γ (speciesIdx a) • chainGlGen x (speciesIdx a) (holeIdx N) -
          chainGlGen x (speciesIdx a) (speciesIdx a))) =
        chainSiteOp x (∑ a : Fin (N - 1),
          (γ (speciesIdx a) • fundGlGen (speciesIdx a) (holeIdx N) -
            fundGlGen (speciesIdx a) (speciesIdx a))) := by
    intro x γ; rw [chainSiteOp_sum]
    refine sum_congr rfl fun _ _ ↦ ?_
    rw [chainSiteOp_sub, chainSiteOp_smul, chainGlGen, chainGlGen]
  congr 1
  · congr 1
    · rw [chainHPrimeLeft, hlift, chainS2, chainS2Inv,
        conj_prod_chainSiteOp_single (fun _ ↦ siteS2_mul_siteS2Inv β),
        siteS2_mul_hPrimeSite_mul_siteS2Inv α β, chainSiteOp_add, chainSiteOp_sub, chainSiteOp_one,
        chainSiteOp_sum, chainHDoublePrimeLeft, chainGlGen]
      congr 1; exact sum_congr rfl fun _ _ ↦ by rw [chainSiteOp_smul, chainGlGen]
    · exact conj_uniform_chainBulkHamiltonian (siteS2_mul_siteS2Inv β)
  · rw [chainHPrimeRight, hlift, chainS2, chainS2Inv,
      conj_prod_chainSiteOp_single (fun _ ↦ siteS2_mul_siteS2Inv β),
      siteS2_mul_hPrimeSite_mul_siteS2Inv β β]
    simp [chainSiteOp_sub, chainHDoublePrimeRight, chainGlGen]

/-- Combined chain similarity transformation $S = S_2 S_1$ (`\eqref{similarity}`). -/
noncomputable def chainS (L : ℕ) {N : ℕ} [NeZero N] (β : Fin N → ℝ) :
    Matrix (ChainConfig L N) (ChainConfig L N) ℝ :=
  chainS2 L β * chainS1 L N

/-- Combined chain inverse similarity transformation $S^{-1} = S_1^{-1} S_2^{-1}$. -/
noncomputable def chainSInv (L : ℕ) {N : ℕ} [NeZero N] (β : Fin N → ℝ) :
    Matrix (ChainConfig L N) (ChainConfig L N) ℝ :=
  chainS1Inv L N * chainS2Inv L β

@[simp]
theorem chainS_mul_chainSInv (L : ℕ) {N : ℕ} [NeZero N] (β : Fin N → ℝ) :
    chainS L β * chainSInv L β = 1 := by
  rw [chainS, chainSInv, Matrix.mul_assoc, ← Matrix.mul_assoc (chainS1 L N),
    chainS1_mul_chainS1Inv, Matrix.one_mul, chainS2_mul_chainS2Inv]

@[simp]
theorem chainSInv_mul_chainS (L : ℕ) {N : ℕ} [NeZero N] (β : Fin N → ℝ) :
    chainSInv L β * chainS L β = 1 := by
  rw [chainS, chainSInv, Matrix.mul_assoc, ← Matrix.mul_assoc (chainS2Inv L β),
    chainS2Inv_mul_chainS2, Matrix.one_mul, chainS1Inv_mul_chainS1]

/-- **Combined similarity transformation** (`\eqref{similarity}`): $S H S^{-1} = H''$ whenever
$\sum_{A=1}^N \alpha_A = 1$ and $\sum_{A=1}^N \beta_A = 1$. -/
theorem chainS_mul_chainHamiltonian_mul_chainSInv {L N : ℕ} [NeZero L] [NeZero N]
    {α β : Fin N → ℝ} (hα : ∑ A : Fin N, α A = 1) (hβ : ∑ A : Fin N, β A = 1) :
    chainS L β * chainHamiltonian α β * chainSInv L β = chainHDoublePrime α β := by
  have hassoc : chainS L β * chainHamiltonian α β * chainSInv L β =
      chainS2 L β * (chainS1 L N * chainHamiltonian α β * chainS1Inv L N) * chainS2Inv L β := by
    simp only [chainS, chainSInv, Matrix.mul_assoc]
  rw [hassoc, chainS1_mul_chainHamiltonian_mul_chainS1Inv hα hβ,
    chainS2_mul_chainHPrime_mul_chainS2Inv]

/-- Inverse combined similarity relation $H = S^{-1} H'' S$ (Section 4.4.1). -/
theorem chainSInv_mul_chainHDoublePrime_mul_chainS {L N : ℕ} [NeZero L] [NeZero N]
    {α β : Fin N → ℝ} (hα : ∑ A : Fin N, α A = 1) (hβ : ∑ A : Fin N, β A = 1) :
    chainSInv L β * chainHDoublePrime α β * chainS L β = chainHamiltonian α β := by
  rw [← chainS_mul_chainHamiltonian_mul_chainSInv hα hβ,
    ← Matrix.mul_assoc (chainSInv L β), ← Matrix.mul_assoc (chainSInv L β), chainSInv_mul_chainS,
    Matrix.one_mul, Matrix.mul_assoc, chainSInv_mul_chainS, Matrix.mul_one]

private lemma conj_mulVec_eq_zero_iff {S : Type*} [Fintype S] [DecidableEq S]
    {P Q A B : Matrix S S ℝ} (hQP : Q * P = 1) (hB : P * A * Q = B) (v : S → ℝ) :
    A *ᵥ v = 0 ↔ B *ᵥ (P *ᵥ v) = 0 := by
  rw [← hB, mulVec_mulVec, Matrix.mul_assoc, hQP, Matrix.mul_one, ← mulVec_mulVec]
  refine ⟨fun h ↦ by rw [h, mulVec_zero], fun h ↦ ?_⟩
  rw [← one_mulVec (A *ᵥ v), ← hQP, ← mulVec_mulVec, h, mulVec_zero]

/-- Ground-state equivalence $H |\Psi\rangle = 0 \iff H' (S_1 |\Psi\rangle) = 0$
(`\eqref{S1-Inverse}`). -/
theorem chainHamiltonian_mulVec_eq_zero_iff {L N : ℕ} [NeZero L] [NeZero N]
    {α β : Fin N → ℝ} (hα : ∑ A : Fin N, α A = 1) (hβ : ∑ A : Fin N, β A = 1)
    (ψ : ChainConfig L N → ℝ) :
    chainHamiltonian (L := L) α β *ᵥ ψ = 0 ↔
      chainHPrime (L := L) α β *ᵥ (chainS1 L N *ᵥ ψ) = 0 :=
  conj_mulVec_eq_zero_iff (chainS1Inv_mul_chainS1 L N)
    (chainS1_mul_chainHamiltonian_mul_chainS1Inv hα hβ) ψ

/-- Inverse ground-state equivalence $H (S_1^{-1} |\Psi'\rangle) = 0 \iff H' |\Psi'\rangle = 0$
(`\eqref{S1-Inverse}`). -/
theorem chainHamiltonian_mulVec_chainS1Inv_eq_zero_iff {L N : ℕ} [NeZero L] [NeZero N]
    {α β : Fin N → ℝ} (hα : ∑ A : Fin N, α A = 1) (hβ : ∑ A : Fin N, β A = 1)
    (ψ' : ChainConfig L N → ℝ) :
    chainHamiltonian (L := L) α β *ᵥ (chainS1Inv L N *ᵥ ψ') = 0 ↔
      chainHPrime (L := L) α β *ᵥ ψ' = 0 := by
  rw [chainHamiltonian_mulVec_eq_zero_iff hα hβ,
    mulVec_mulVec ψ' (chainS1 L N) (chainS1Inv L N), chainS1_mul_chainS1Inv, one_mulVec]

/-- Ground-state equivalence $H' |\Psi'\rangle = 0 \iff H'' (S_2 |\Psi'\rangle) = 0$
(`\eqref{S2-Inverse}`). -/
theorem chainHPrime_mulVec_eq_zero_iff {L N : ℕ} [NeZero L] [NeZero N]
    (α β : Fin N → ℝ) (ψ' : ChainConfig L N → ℝ) :
    chainHPrime (L := L) α β *ᵥ ψ' = 0 ↔
      chainHDoublePrime (L := L) α β *ᵥ (chainS2 L β *ᵥ ψ') = 0 :=
  conj_mulVec_eq_zero_iff (chainS2Inv_mul_chainS2 L β)
    (chainS2_mul_chainHPrime_mul_chainS2Inv α β) ψ'

/-- Inverse ground-state equivalence $H' (S_2^{-1} |\Psi''\rangle) = 0 \iff H'' |\Psi''\rangle = 0$
(`\eqref{S2-Inverse}`). -/
theorem chainHPrime_mulVec_chainS2Inv_eq_zero_iff {L N : ℕ} [NeZero L] [NeZero N]
    (α β : Fin N → ℝ) (ψ'' : ChainConfig L N → ℝ) :
    chainHPrime (L := L) α β *ᵥ (chainS2Inv L β *ᵥ ψ'') = 0 ↔
      chainHDoublePrime (L := L) α β *ᵥ ψ'' = 0 := by
  rw [chainHPrime_mulVec_eq_zero_iff, mulVec_mulVec ψ'' (chainS2 L β) (chainS2Inv L β),
    chainS2_mul_chainS2Inv, one_mulVec]

/-- Combined ground-state equivalence $H |\Psi\rangle = 0 \iff H'' (S |\Psi\rangle) = 0$
(Section 4.4.1). -/
theorem chainHamiltonian_mulVec_eq_zero_iff_doublePrime {L N : ℕ} [NeZero L] [NeZero N]
    {α β : Fin N → ℝ} (hα : ∑ A : Fin N, α A = 1) (hβ : ∑ A : Fin N, β A = 1)
    (ψ : ChainConfig L N → ℝ) :
    chainHamiltonian (L := L) α β *ᵥ ψ = 0 ↔
      chainHDoublePrime (L := L) α β *ᵥ (chainS L β *ᵥ ψ) = 0 :=
  conj_mulVec_eq_zero_iff (chainSInv_mul_chainS L β)
    (chainS_mul_chainHamiltonian_mul_chainSInv hα hβ) ψ

/-- Inverse combined ground-state equivalence $H (S^{-1} |\Psi''\rangle) = 0 \iff
H'' |\Psi''\rangle = 0$ (Section 4.4.1). -/
theorem chainHamiltonian_mulVec_chainSInv_eq_zero_iff {L N : ℕ} [NeZero L] [NeZero N]
    {α β : Fin N → ℝ} (hα : ∑ A : Fin N, α A = 1) (hβ : ∑ A : Fin N, β A = 1)
    (ψ'' : ChainConfig L N → ℝ) :
    chainHamiltonian (L := L) α β *ᵥ (chainSInv L β *ᵥ ψ'') = 0 ↔
      chainHDoublePrime (L := L) α β *ᵥ ψ'' = 0 := by
  rw [chainHamiltonian_mulVec_eq_zero_iff_doublePrime hα hβ,
    mulVec_mulVec ψ'' (chainS L β) (chainSInv L β), chainS_mul_chainSInv, one_mulVec]

end Papers.arxiv_2312_15532
