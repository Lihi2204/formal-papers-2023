module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikash Bhattacharjya, Hermie Monterde,
   Hiranmoy Pal, "Quantum walks on blow-up graphs", arXiv:2308.13887 (v1),
   https://arxiv.org/abs/2308.13887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.LexProductMetric
public import PaperLib.Combinatorics.SimpleGraph.LocalFractionalMetric
public import PaperLib.Combinatorics.SpectralGraph.QuantumStateTransfer
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import PaperLib.NumberTheory.DiophantineApproximation.LinearKronecker

/-!
# Blow-Up Graphs, Twin Sets, Kronecker Approximation, and Transition Matrix Decomposition

This module formalizes the foundational definitions and spectral decomposition results from
Sections 1–3 of Bikash Bhattacharjya, Hermie Monterde, and Hiranmoy Pal,
*Quantum walks on blow-up graphs* (`arXiv:2308.13887v1`).

## Main declarations

- **Blow-up graph & regularity**: `Papers.arxiv_2308_13887.blowUp`,
  `Papers.arxiv_2308_13887.blowUp_def`, `Papers.arxiv_2308_13887.blowUp_adj`,
  `Papers.arxiv_2308_13887.blowUpIsoLexProd`,
  `Papers.arxiv_2308_13887.blowUpIsoCanonicalBlowup`,
  `Papers.arxiv_2308_13887.blowUpOneIso`,
  `Papers.arxiv_2308_13887.isRegularOfDegree_blowUp`.
- **Twin vertices & twin sets**: `Papers.arxiv_2308_13887.AreTwins`,
  `Papers.arxiv_2308_13887.IsTwinSet`, `Papers.arxiv_2308_13887.fiberSet`,
  `Papers.arxiv_2308_13887.isTwinSet_fiberSet`,
  `Papers.arxiv_2308_13887.isTwinSet_fiberSet_union_iff`.
- **Kronecker's approximation theorem**:
  `Papers.arxiv_2308_13887.kronecker_approx_of_linearIndependent`.
- **Almost periodicity & proper PGST**:
  `Papers.arxiv_2308_13887.IsAlmostPeriodicAtWith`,
  `Papers.arxiv_2308_13887.isAlmostPeriodicAtWith_def`,
  `Papers.arxiv_2308_13887.IsAlmostPeriodicAt`,
  `Papers.arxiv_2308_13887.isAlmostPeriodicAt_def`,
  `Papers.arxiv_2308_13887.IsAlmostPeriodicGraph`,
  `Papers.arxiv_2308_13887.isAlmostPeriodicGraph_def`,
  `Papers.arxiv_2308_13887.HasProperPGST`,
  `Papers.arxiv_2308_13887.hasProperPGST_def`.
- **Spectral projections, transition matrix & supports of blow-ups**:
  `Papers.arxiv_2308_13887.adjMatrix_blowUp`,
  `Papers.arxiv_2308_13887.spectralProj_blowUp_mul_of_ne_zero`,
  `Papers.arxiv_2308_13887.spectralProj_blowUp_zero`,
  `Papers.arxiv_2308_13887.spectralProj_blowUp_eq_zero`,
  `Papers.arxiv_2308_13887.quantumWalk_blowUp_eq`,
  `Papers.arxiv_2308_13887.quantumWalk_blowUp_eq_of_zero_notMem`,
  `Papers.arxiv_2308_13887.quantumWalk_blowUp_apply_of_ne`,
  `Papers.arxiv_2308_13887.quantumWalk_blowUp_apply_diag`,
  `Papers.arxiv_2308_13887.roots_charpoly_blowUp`,
  `Papers.arxiv_2308_13887.eigenvalueSupport_blowUp`.

## Source correspondence

Corresponds to `arXiv_Version_2.tex` (`arXiv:2308.13887v1`):
- Section 1 (Introduction): `IsAlmostPeriodicAtWith`, `IsAlmostPeriodicAt`,
  `IsAlmostPeriodicGraph`, `blowUpIsoLexProd`.
- Section 2: `blowUp`,
  `isRegularOfDegree_blowUp`, `AreTwins`, `IsTwinSet`, `fiberSet`, `isTwinSet_fiberSet`,
  `isTwinSet_fiberSet_union_iff`, `kronecker_approx_of_linearIndependent`,
  `blowUpTwoPathGraphThreeWitness`.
- Section 3 (`\label{qst}`, `\eqref{sc1}`, `\eqref{peq3}`, `\eqref{eq3}`):
  `adjMatrix_blowUp`, `spectralProj_blowUp_mul_of_ne_zero`, `spectralProj_blowUp_zero`,
  `spectralProj_blowUp_eq_zero`, `quantumWalk_blowUp_eq`,
  `quantumWalk_blowUp_eq_of_zero_notMem`, `quantumWalk_blowUp_apply_of_ne`,
  `quantumWalk_blowUp_apply_diag`, `roots_charpoly_blowUp`, `eigenvalueSupport_blowUp`.
- Section 5 (`HasProperPGST`): `HasProperPGST`.

## Formalization Notes

None in Sections 1–3.
-/

public section

open Filter SimpleGraph
open scoped Matrix Kronecker Topology

namespace Papers.arxiv_2308_13887

/-! ### 1. Blow-Up Graphs, Regularity, and Twin Sets -/

section BlowUp

variable {V : Type*}

/-- The `n`-fold blow-up of a simple graph `G` on `V`, with vertex set `ZMod n × V`, where
`(l, u)` and `(m, v)` are adjacent if and only if `u` and `v` are adjacent in `G`. -/
@[expose] def blowUp (n : ℕ) (G : SimpleGraph V) : SimpleGraph (ZMod n × V) where
  Adj p q := G.Adj p.2 q.2
  symm.symm _ _ h := h.symm
  loopless.irrefl _ h := G.loopless.irrefl _ h

/-- Definitional expansion of `blowUp`. -/
theorem blowUp_def (n : ℕ) (G : SimpleGraph V) :
    blowUp n G =
      { Adj := fun p q ↦ G.Adj p.2 q.2
        symm.symm := fun _ _ h ↦ h.symm
        loopless.irrefl := fun _ h ↦ G.loopless.irrefl _ h } := rfl

/-- Two vertices `(l, u)` and `(m, v)` are adjacent in `blowUp n G` iff `G.Adj u v`. -/
@[simp, grind =]
theorem blowUp_adj {n : ℕ} {G : SimpleGraph V} {p q : ZMod n × V} :
    (blowUp n G).Adj p q ↔ G.Adj p.2 q.2 := Iff.rfl

/-- Decidable adjacency for `blowUp n G`. -/
instance instDecidableRelBlowUpAdj (n : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (blowUp n G).Adj :=
  fun p q ↦ decidable_of_iff (G.Adj p.2 q.2) blowUp_adj.symm

/-- The blow-up `blowUp n G` is canonically isomorphic to the lexicographic product
`G.lexProd (⊥ : SimpleGraph (ZMod n))` via `Equiv.prodComm`. -/
def blowUpIsoLexProd (n : ℕ) (G : SimpleGraph V) :
    blowUp n G ≃g G.lexProd (⊥ : SimpleGraph (ZMod n)) where
  toEquiv := Equiv.prodComm (ZMod n) V
  map_rel_iff' := by simp [lexProd_adj]

/-- For `n ≥ 1` (`[NeZero n]`), `blowUp n G` is canonically isomorphic to the shared
`PaperLib` blow-up carrier `G.blowup (fun _ ↦ n)`. -/
def blowUpIsoCanonicalBlowup (n : ℕ) [NeZero n] (G : SimpleGraph V) :
    blowUp n G ≃g G.blowup (fun _ ↦ n) where
  toFun p := ⟨p.2, (ZMod.finEquiv n).symm p.1⟩
  invFun x := ((ZMod.finEquiv n) x.2, x.1)
  left_inv p := by simp
  right_inv x := by cases x; simp
  map_rel_iff' := Iff.rfl

/-- For `n = 1`, `blowUp 1 G` is canonically isomorphic to `G`. -/
def blowUpOneIso (G : SimpleGraph V) : blowUp 1 G ≃g G where
  toFun p := p.2
  invFun v := (0, v)
  left_inv p := Prod.ext (Subsingleton.elim 0 p.1) rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- If `G` is `r`-regular and `n ≥ 1`, then `blowUp n G` is `(n * r)`-regular. -/
theorem isRegularOfDegree_blowUp [Fintype V] {n r : ℕ} [NeZero n] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsRegularOfDegree r) :
    (blowUp n G).IsRegularOfDegree (n * r) := by
  intro ⟨l, u⟩
  have hnb : (blowUp n G).neighborFinset (l, u) = Finset.univ ×ˢ G.neighborFinset u := by
    ext ⟨m, v⟩; simp
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_product, Finset.card_univ, ZMod.card,
    card_neighborFinset_eq_degree, hG u]

/-- Two vertices `u` and `v` in `G` are *twins* if `N(u) \ {v} = N(v) \ {u}`. -/
def AreTwins (G : SimpleGraph V) (u v : V) : Prop :=
  G.neighborSet u \ {v} = G.neighborSet v \ {u}

/-- Definitional expansion of `AreTwins`. -/
theorem areTwins_def (G : SimpleGraph V) (u v : V) :
    AreTwins G u v ↔ G.neighborSet u \ {v} = G.neighborSet v \ {u} := Iff.rfl

/-- Characterization of `AreTwins` in terms of adjacency to third vertices. -/
theorem areTwins_iff (G : SimpleGraph V) (u v : V) :
    AreTwins G u v ↔ ∀ w : V, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w) := by
  rw [areTwins_def, Set.ext_iff]
  constructor
  · intro h w hwu hwv
    have hw := h w
    simpa [mem_neighborSet, hwv, hwu] using hw
  · intro h w
    by_cases hwu : w = u
    · subst hwu; simp [mem_neighborSet]
    · by_cases hwv : w = v
      · subst hwv; simp [mem_neighborSet]
      · simp [mem_neighborSet, hwu, hwv, h w hwu hwv]

/-- A *twin set* in `G` is a set of vertices whose elements are pairwise twins. -/
def IsTwinSet (G : SimpleGraph V) (S : Set V) : Prop :=
  S.Pairwise (AreTwins G)

/-- Definitional expansion of `IsTwinSet`. -/
theorem isTwinSet_def (G : SimpleGraph V) (S : Set V) :
    IsTwinSet G S ↔ S.Pairwise (AreTwins G) := Iff.rfl

/-- The fiber `T_u = {(j, u) : j ∈ ZMod n}` of a vertex `u` in `blowUp n G`. -/
def fiberSet (n : ℕ) (u : V) : Set (ZMod n × V) :=
  {p | p.2 = u}

@[simp, grind =]
theorem mem_fiberSet_iff {n : ℕ} {u : V} {p : ZMod n × V} :
    p ∈ fiberSet n u ↔ p.2 = u := Iff.rfl

/-- For every vertex `u` of `G`, `fiberSet n u` is a twin set in `blowUp n G`. -/
theorem isTwinSet_fiberSet (n : ℕ) (G : SimpleGraph V) (u : V) :
    IsTwinSet (blowUp n G) (fiberSet n u) := by
  intro p hp q hq _
  rw [areTwins_iff]
  intro w _ _
  simp [mem_fiberSet_iff.mp hp, mem_fiberSet_iff.mp hq]

/-- **Proposition 1**: For `n ≥ 2` and distinct vertices `u ≠ v` of `G`,
`T_u ∪ T_v` is a twin set in `blowUp n G` iff `u` and `v` are non-adjacent twins in `G`. -/
theorem isTwinSet_fiberSet_union_iff {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph V) {u v : V}
    (huv : u ≠ v) :
    IsTwinSet (blowUp n G) (fiberSet n u ∪ fiberSet n v) ↔ ¬ G.Adj u v ∧ AreTwins G u v := by
  have : Fact (1 < n) := ⟨by omega⟩
  constructor
  · intro htwin
    have h0 : ((0 : ZMod n), u) ∈ fiberSet n u ∪ fiberSet n v := Or.inl rfl
    have h1 : ((0 : ZMod n), v) ∈ fiberSet n u ∪ fiberSet n v := Or.inr rfl
    have hne : ((0 : ZMod n), u) ≠ ((0 : ZMod n), v) := fun h ↦ huv (congrArg Prod.snd h)
    have hpair := (areTwins_iff _ _ _).mp (htwin h0 h1 hne)
    refine ⟨fun hadj ↦ ?_, (areTwins_iff _ _ _).mpr fun w hwu hwv ↦ ?_⟩
    · have h1ne : ((1 : ZMod n), u) ≠ ((0 : ZMod n), u) :=
        fun h ↦ one_ne_zero (congrArg Prod.fst h)
      have hbad := hpair ((1 : ZMod n), u) h1ne (fun h ↦ huv (congrArg Prod.snd h))
      exact absurd (hbad.mpr hadj.symm) (by simp)
    · have hwu' : ((0 : ZMod n), w) ≠ ((0 : ZMod n), u) := fun h ↦ hwu (congrArg Prod.snd h)
      have hwv' : ((0 : ZMod n), w) ≠ ((0 : ZMod n), v) := fun h ↦ hwv (congrArg Prod.snd h)
      simpa using hpair ((0 : ZMod n), w) hwu' hwv'
  · rintro ⟨hnadj, htw⟩ p hp q hq _
    rw [areTwins_iff]
    intro ⟨k, w⟩ _ _
    have hp' : p.2 = u ∨ p.2 = v := hp
    have hq' : q.2 = u ∨ q.2 = v := hq
    have hvu : ¬ G.Adj v u := fun h ↦ hnadj h.symm
    have hadj_iff : G.Adj u w ↔ G.Adj v w := by
      by_cases hwu : w = u
      · rw [hwu]; exact ⟨fun h ↦ False.elim (G.loopless.irrefl u h), fun h ↦ False.elim (hvu h)⟩
      · by_cases hwv : w = v
        · rw [hwv]; exact ⟨fun h ↦ False.elim (hnadj h), fun h ↦ False.elim (G.loopless.irrefl v h)⟩
        · exact (areTwins_iff G u v).mp htw w hwu hwv
    rcases hp' with hpu | hpv <;> rcases hq' with hqu | hqv
    · simp [hpu, hqu]
    · simp only [blowUp_adj, hpu, hqv]; exact hadj_iff
    · simp only [blowUp_adj, hpv, hqu]; exact hadj_iff.symm
    · simp [hpv, hqv]

/-- **Figure 1**: Concrete verification on `blowUp 2 (pathGraph 3)` showing the
six vertices `(0, a), (0, b), (0, c), (1, a), (1, b), (1, c)` and exact cross-fiber edges. -/
theorem blowUpTwoPathGraphThreeWitness :
    (blowUp 2 (pathGraph 3)).Adj (0, 0) (0, 1) ∧
    (blowUp 2 (pathGraph 3)).Adj (0, 0) (1, 1) ∧
    (blowUp 2 (pathGraph 3)).Adj (1, 0) (0, 1) ∧
    (blowUp 2 (pathGraph 3)).Adj (1, 0) (1, 1) ∧
    ¬ (blowUp 2 (pathGraph 3)).Adj (0, 0) (1, 0) ∧
    ¬ (blowUp 2 (pathGraph 3)).Adj (0, 0) (1, 2) := by
  simp only [blowUp_adj]
  decide

end BlowUp

/-! ### 2. Kronecker's Approximation Theorem -/

section Kronecker

/-- **Theorem 1 (`\label{kron}`, Kronecker's approximation theorem)**: If `1, θ₁, ..., θ_l` are
real numbers linearly independent over `ℚ`, then for any `α₁, ..., α_l ∈ ℝ` and `ε > 0`, there
exist `q ∈ ℤ` and `p₁, ..., p_l ∈ ℤ` such that `|q * θ_j - p_j - α_j| < ε` for all `j`. -/
theorem kronecker_approx_of_linearIndependent {ι : Type*} [Finite ι] (θ α : ι → ℝ)
    (hli : LinearIndependent ℚ (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) θ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (q : ℤ) (p : ι → ℤ), ∀ j : ι, |(q : ℝ) * θ j - (p j : ℝ) - α j| < ε := by
  have := Fintype.ofFinite ι
  let A : Matrix ι Unit ℝ := Matrix.of fun j _ ↦ θ j
  have hA : ∀ r : ι → ℚ,
      (∀ u : Unit, (Aᵀ *ᵥ (fun j ↦ (r j : ℝ))) u ∈ Set.range ((↑) : ℚ → ℝ)) → r = 0 := by
    intro r hr
    obtain ⟨q₀, hq₀⟩ := hr ()
    have hsum : ∑ j : ι, (r j : ℝ) * θ j = (q₀ : ℝ) := by
      simpa [A, Matrix.mulVec, dotProduct, mul_comm] using hq₀.symm
    let c : Unit ⊕ ι → ℚ := Sum.elim (fun _ ↦ -q₀) r
    have hc : ∑ x : Unit ⊕ ι, c x • Sum.elim (fun _ : Unit ↦ (1 : ℝ)) θ x = 0 := by
      rw [Fintype.sum_sum_type]
      simp only [c, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, PUnit.default_eq_unit,
        Finset.sum_singleton, Rat.smul_def, mul_one, Rat.cast_neg]
      linarith
    have hc0 := Fintype.linearIndependent_iff.mp hli c hc
    ext j
    exact hc0 (Sum.inr j)
  obtain ⟨x, y, happrox⟩ := Matrix.exists_int_add_mulVec_abs_sub_lt A hA α hε
  refine ⟨y (), fun j ↦ -x j, fun j ↦ ?_⟩
  have hj := happrox j
  simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.univ_unique,
    PUnit.default_eq_unit, Finset.sum_singleton, Int.cast_neg, sub_neg_eq_add] at hj ⊢
  convert hj using 2
  ring

end Kronecker

/-! ### 3. Almost Periodicity and Proper PGST Definitions -/

section AlmostPeriodicDefs

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `G` is *almost periodic at `u` with phase factor `γ` along `τ : ℕ → ℝ`* if `‖γ‖ = 1` and
`G.quantumWalk (τ k) u u → γ`. -/
def IsAlmostPeriodicAtWith (u : V) (γ : ℂ) (τ : ℕ → ℝ) : Prop :=
  ‖γ‖ = 1 ∧ Filter.Tendsto (fun k ↦ G.quantumWalk (τ k) u u) Filter.atTop (𝓝 γ)

/-- Definitional expansion of `IsAlmostPeriodicAtWith`. -/
theorem isAlmostPeriodicAtWith_def (u : V) (γ : ℂ) (τ : ℕ → ℝ) :
    IsAlmostPeriodicAtWith G u γ τ ↔
      ‖γ‖ = 1 ∧ Filter.Tendsto (fun k ↦ G.quantumWalk (τ k) u u) Filter.atTop (𝓝 γ) :=
  Iff.rfl

/-- `G` is *almost periodic at `u`* if there exist a unit phase `γ` and sequence `τ : ℕ → ℝ`
with `G.quantumWalk (τ k) u u → γ`. -/
def IsAlmostPeriodicAt (u : V) : Prop :=
  ∃ (γ : ℂ) (τ : ℕ → ℝ), IsAlmostPeriodicAtWith G u γ τ

/-- Definitional expansion of `IsAlmostPeriodicAt`. -/
theorem isAlmostPeriodicAt_def (u : V) :
    IsAlmostPeriodicAt G u ↔ ∃ (γ : ℂ) (τ : ℕ → ℝ), IsAlmostPeriodicAtWith G u γ τ :=
  Iff.rfl

/-- `G` is *almost periodic* if there exist a unit phase `γ` and sequence `τ : ℕ → ℝ` such that
`G.quantumWalk (τ k) → γ • 1` entrywise. -/
def IsAlmostPeriodicGraph : Prop :=
  ∃ (γ : ℂ) (τ : ℕ → ℝ), ‖γ‖ = 1 ∧
    ∀ u v : V, Filter.Tendsto (fun k ↦ G.quantumWalk (τ k) u v) Filter.atTop
      (𝓝 (if u = v then γ else 0))

/-- Definitional expansion of `IsAlmostPeriodicGraph`. -/
theorem isAlmostPeriodicGraph_def :
    IsAlmostPeriodicGraph G ↔
      ∃ (γ : ℂ) (τ : ℕ → ℝ), ‖γ‖ = 1 ∧
        ∀ u v : V, Filter.Tendsto (fun k ↦ G.quantumWalk (τ k) u v) Filter.atTop
          (𝓝 (if u = v then γ else 0)) :=
  Iff.rfl

/-- *Proper* pretty good state transfer holds between `u` and `v` if `G` admits PGST between `u`
and `v`, but `u` is not periodic at any time `τ > 0`. -/
def HasProperPGST (u v : V) : Prop :=
  G.HasPrettyGoodStateTransfer u v ∧ ¬ ∃ τ : ℝ, G.IsPeriodicAt u τ

/-- Definitional expansion of `HasProperPGST`. -/
theorem hasProperPGST_def (u v : V) :
    HasProperPGST G u v ↔ G.HasPrettyGoodStateTransfer u v ∧ ¬ ∃ τ : ℝ, G.IsPeriodicAt u τ :=
  Iff.rfl

end AlmostPeriodicDefs

/-! ### 4. Spectral Projections and Transition Matrix of Blow-Up Graphs -/

section BlowUpSpectral

/-- The all-ones `n × n` matrix indexed by `ZMod n`. -/
@[expose] def allOnesZMod (n : ℕ) (R : Type*) [One R] : Matrix (ZMod n) (ZMod n) R :=
  Matrix.of fun _ _ ↦ 1

@[simp]
theorem allOnesZMod_apply (n : ℕ) (R : Type*) [One R] (i j : ZMod n) :
    allOnesZMod n R i j = 1 := rfl

theorem allOnesZMod_mul_self (n : ℕ) [NeZero n] (R : Type*) [Semiring R] :
    allOnesZMod n R * allOnesZMod n R = (n : R) • allOnesZMod n R := by
  ext i j
  simp [Matrix.mul_apply, allOnesZMod_apply]

/-- The adjacency matrix of `blowUp n G` is `J_n ⊗ A(G)`. -/
theorem adjMatrix_blowUp {V : Type*} (n : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Type*) [Semiring R] :
    (blowUp n G).adjMatrix R = allOnesZMod n R ⊗ₖ G.adjMatrix R := by
  ext ⟨l, u⟩ ⟨m, v⟩
  by_cases h : G.Adj u v <;> simp [adjMatrix_apply, h]

section SpectralDecomposition

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma spectralProj_apply_comm (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ : ℝ) (u v : V) :
    G.spectralProj θ u v = G.spectralProj θ v u :=
  congrArg (fun M : Matrix V V ℝ ↦ M v u) (G.spectralProj_transpose θ)

private noncomputable def blowUpCandidateProj (n : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : ℝ) : Matrix (ZMod n × V) (ZMod n × V) ℝ :=
  if μ = 0 then
    1 - ((1 : ℝ) / n) • (allOnesZMod n ℝ ⊗ₖ (1 - G.spectralProj 0))
  else
    ((1 : ℝ) / n) • (allOnesZMod n ℝ ⊗ₖ G.spectralProj (μ / n))

private lemma blowUpCandidateProj_isSymm (n : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : ℝ) :
    (blowUpCandidateProj n G μ).IsSymm := by
  unfold blowUpCandidateProj
  split_ifs
  · ext ⟨l, u⟩ ⟨m, v⟩
    simp [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      spectralProj_apply_comm G 0 u v, eq_comm]
  · ext ⟨l, u⟩ ⟨m, v⟩
    simp [Matrix.smul_apply, Matrix.kroneckerMap_apply, spectralProj_apply_comm G (μ / n) u v]

private lemma blowUpCandidateProj_mul_self {n : ℕ} [NeZero n] (G : SimpleGraph V)
    [DecidableRel G.Adj] (μ : ℝ) :
    blowUpCandidateProj n G μ * blowUpCandidateProj n G μ = blowUpCandidateProj n G μ := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  let K0 : Matrix (ZMod n × V) (ZMod n × V) ℝ := allOnesZMod n ℝ ⊗ₖ (1 - G.spectralProj 0)
  have hK0 : K0 * K0 = (n : ℝ) • K0 := by
    dsimp only [K0]
    rw [← Matrix.mul_kronecker_mul, allOnesZMod_mul_self, Matrix.smul_kronecker]
    congr 1
    rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, G.spectralProj_mul_self 0]
    abel_nf
  unfold blowUpCandidateProj
  split_ifs
  · change (1 - ((1 : ℝ) / n) • K0) * (1 - ((1 : ℝ) / n) • K0) = 1 - ((1 : ℝ) / n) • K0
    rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, hK0,
      smul_smul, smul_smul]
    have hcoeff : ((1 : ℝ) / n) * ((1 : ℝ) / n) * (n : ℝ) = (1 : ℝ) / n := by field_simp
    rw [hcoeff]
    abel_nf
  · rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, allOnesZMod_mul_self,
      G.spectralProj_mul_self, Matrix.smul_kronecker, smul_smul, smul_smul]
    congr 1; field_simp

private lemma adjMatrix_mul_blowUpCandidateProj {n : ℕ} [NeZero n] (G : SimpleGraph V)
    [DecidableRel G.Adj] (μ : ℝ) :
    (blowUp n G).adjMatrix ℝ * blowUpCandidateProj n G μ = μ • blowUpCandidateProj n G μ := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [adjMatrix_blowUp]
  unfold blowUpCandidateProj
  split_ifs with hμ
  · subst hμ
    rw [zero_smul, mul_sub, mul_one, Matrix.mul_smul, ← Matrix.mul_kronecker_mul,
      allOnesZMod_mul_self, Matrix.smul_kronecker, smul_smul, mul_sub, mul_one,
      G.adjMatrix_mul_spectralProj 0, zero_smul, sub_zero]
    have hcoeff : ((1 : ℝ) / n) * (n : ℝ) = 1 := by field_simp
    rw [hcoeff, one_smul, sub_self]
  · rw [Matrix.mul_smul, ← Matrix.mul_kronecker_mul, allOnesZMod_mul_self,
      G.adjMatrix_mul_spectralProj, Matrix.smul_kronecker, Matrix.kronecker_smul,
      smul_smul, smul_smul, smul_smul]
    congr 1; field_simp

private lemma blowUpCandidateProj_eq_zero_of_notMem (n : ℕ) (G : SimpleGraph V)
    [DecidableRel G.Adj] {μ : ℝ} (hμ0 : μ ≠ 0)
    (hμ : μ / n ∉ ((G.adjMatrix ℝ).charpoly).roots.toFinset) :
    blowUpCandidateProj n G μ = 0 := by
  simp [blowUpCandidateProj, hμ0, G.spectralProj_eq_zero_of_notMem hμ]

private noncomputable def blowUpCandidateSupport (n : ℕ) (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset ℝ :=
  insert 0 (((G.adjMatrix ℝ).charpoly).roots.toFinset.image fun θ ↦ (n : ℝ) * θ)

private lemma sum_blowUpCandidateProj {n : ℕ} [NeZero n] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ μ ∈ blowUpCandidateSupport n G, blowUpCandidateProj n G μ = 1 := by
  classical
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  let R := ((G.adjMatrix ℝ).charpoly).roots.toFinset
  have hsplit : blowUpCandidateSupport n G =
      insert 0 ((R.erase 0).image fun θ ↦ (n : ℝ) * θ) := by
    ext μ
    simp only [blowUpCandidateSupport, Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨θ, hθ, rfl⟩)
      · exact Or.inl rfl
      · by_cases hθ0 : θ = 0
        · subst hθ0; exact Or.inl (by simp)
        · exact Or.inr ⟨θ, ⟨hθ0, hθ⟩, rfl⟩
    · rintro (rfl | ⟨θ, ⟨_, hθ⟩, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨θ, hθ, rfl⟩
  have hnotmem : (0 : ℝ) ∉ (R.erase 0).image (fun θ ↦ (n : ℝ) * θ) := by
    simp [hn_ne]
  have hinj : Set.InjOn (fun θ : ℝ ↦ (n : ℝ) * θ) (R.erase 0 : Set ℝ) :=
    fun _ _ _ _ h ↦ mul_left_cancel₀ hn_ne h
  rw [hsplit, Finset.sum_insert hnotmem, Finset.sum_image hinj]
  have hterm : ∀ θ ∈ R.erase 0, blowUpCandidateProj n G ((n : ℝ) * θ) =
      ((1 : ℝ) / n) • (allOnesZMod n ℝ ⊗ₖ G.spectralProj θ) := by
    intro θ hθ
    have hθ0 : θ ≠ 0 := (Finset.mem_erase.mp hθ).1
    have hmul0 : (n : ℝ) * θ ≠ 0 := mul_ne_zero hn_ne hθ0
    have hdiv : ((n : ℝ) * θ) / (n : ℝ) = θ := mul_div_cancel_left₀ θ hn_ne
    simp [blowUpCandidateProj, hmul0, hdiv]
  rw [Finset.sum_congr rfl hterm]
  have hsum_er : ∑ θ ∈ R.erase 0, G.spectralProj θ = 1 - G.spectralProj 0 := by
    by_cases h0 : (0 : ℝ) ∈ R
    · have h1 := G.sum_spectralProj_eq_one
      rw [← Finset.add_sum_erase R G.spectralProj h0] at h1
      exact eq_sub_of_add_eq' h1
    · rw [Finset.erase_eq_of_notMem h0, G.spectralProj_eq_zero_of_notMem h0, sub_zero]
      exact G.sum_spectralProj_eq_one
  have hsum_kron :
      (∑ θ ∈ R.erase 0, ((1 : ℝ) / n) • (allOnesZMod n ℝ ⊗ₖ G.spectralProj θ)) =
        ((1 : ℝ) / n) • (allOnesZMod n ℝ ⊗ₖ ∑ θ ∈ R.erase 0, G.spectralProj θ) := by
    rw [← Finset.smul_sum]
    congr 1
    ext ⟨l, u⟩ ⟨m, v⟩
    simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
  rw [hsum_kron, hsum_er]
  simp [blowUpCandidateProj]

private lemma blowUpCandidateProj_eq_spectralProj {n : ℕ} [NeZero n] (G : SimpleGraph V)
    [DecidableRel G.Adj] (μ : ℝ) :
    blowUpCandidateProj n G μ = (blowUp n G).spectralProj μ := by
  classical
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hP_range : ∀ x : EuclideanSpace ℝ (ZMod n × V),
      Matrix.toEuclideanLin (blowUpCandidateProj n G μ) x ∈
        (blowUp n G).adjEuclideanEigenspace μ := by
    intro x
    rw [mem_adjEuclideanEigenspace_iff]
    ext p
    have hmul := congrArg (fun M : Matrix (ZMod n × V) (ZMod n × V) ℝ ↦ (M *ᵥ ⇑x) p)
      (adjMatrix_mul_blowUpCandidateProj G μ)
    rw [← Matrix.mulVec_mulVec] at hmul
    simpa only [Matrix.toLpLin_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul] using hmul
  have hP_fix : ∀ x ∈ (blowUp n G).adjEuclideanEigenspace μ,
      Matrix.toEuclideanLin (blowUpCandidateProj n G μ) x = x := by
    intro x hx
    have hAx : (blowUp n G).adjMatrix ℝ *ᵥ ⇑x = μ • ⇑x :=
      (mem_adjEuclideanEigenspace_iff _ _ _).mp hx
    have hother : ∀ μ' ∈ blowUpCandidateSupport n G, μ' ≠ μ →
        blowUpCandidateProj n G μ' *ᵥ ⇑x = 0 := by
      intro μ' _ hne
      have h1 : (blowUp n G).adjMatrix ℝ *ᵥ (blowUpCandidateProj n G μ' *ᵥ ⇑x) =
          μ' • (blowUpCandidateProj n G μ' *ᵥ ⇑x) := by
        rw [Matrix.mulVec_mulVec, adjMatrix_mul_blowUpCandidateProj G μ', Matrix.smul_mulVec]
      have h2 : (blowUp n G).adjMatrix ℝ *ᵥ (blowUpCandidateProj n G μ' *ᵥ ⇑x) =
          μ • (blowUpCandidateProj n G μ' *ᵥ ⇑x) := by
        have hcomm : (blowUp n G).adjMatrix ℝ * blowUpCandidateProj n G μ' =
            blowUpCandidateProj n G μ' * (blowUp n G).adjMatrix ℝ := by
          have hsym := blowUpCandidateProj_isSymm n G μ'
          have hadj_sym := (blowUp n G).isSymm_adjMatrix (α := ℝ)
          have htr := congrArg Matrix.transpose (adjMatrix_mul_blowUpCandidateProj (n := n) G μ')
          rw [Matrix.transpose_mul, Matrix.transpose_smul, hsym.eq, hadj_sym.eq] at htr
          exact (adjMatrix_mul_blowUpCandidateProj (n := n) G μ').trans htr.symm
        rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hAx, Matrix.mulVec_smul]
      have hsub : (μ' - μ) • (blowUpCandidateProj n G μ' *ᵥ ⇑x) = 0 := by
        rw [sub_smul, ← h1, ← h2, sub_self]
      exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
    have hsum1 : (∑ μ' ∈ blowUpCandidateSupport n G, blowUpCandidateProj n G μ') *ᵥ ⇑x = ⇑x := by
      rw [sum_blowUpCandidateProj G, Matrix.one_mulVec]
    rw [Matrix.sum_mulVec] at hsum1
    by_cases hmem : μ ∈ blowUpCandidateSupport n G
    · rw [← Finset.add_sum_erase _ _ hmem] at hsum1
      have hrest : ∑ μ' ∈ (blowUpCandidateSupport n G).erase μ,
          blowUpCandidateProj n G μ' *ᵥ ⇑x = 0 :=
        Finset.sum_eq_zero fun μ' hμ' ↦ hother μ' (Finset.mem_of_mem_erase hμ')
          (Finset.ne_of_mem_erase hμ')
      rw [hrest, add_zero] at hsum1
      ext p
      simpa [Matrix.toLpLin_apply] using congrFun hsum1 p
    · have hall0 : ∑ μ' ∈ blowUpCandidateSupport n G, blowUpCandidateProj n G μ' *ᵥ ⇑x = 0 :=
        Finset.sum_eq_zero fun μ' hμ' ↦ hother μ' hμ' (fun h ↦ hmem (h ▸ hμ'))
      rw [hall0] at hsum1
      have hP0 : blowUpCandidateProj n G μ = 0 := by
        have hμ0 : μ ≠ 0 := fun h ↦ hmem (by simp [blowUpCandidateSupport, h])
        refine blowUpCandidateProj_eq_zero_of_notMem n G hμ0 fun hroot ↦ hmem ?_
        simp only [blowUpCandidateSupport, Finset.mem_insert, Finset.mem_image]
        exact Or.inr ⟨μ / n, hroot, mul_div_cancel₀ μ hn_ne⟩
      ext p
      have hp0 := congrFun hsum1 p
      simpa only [Matrix.toLpLin_apply, hP0, Matrix.zero_mulVec] using hp0
  have hlin : Matrix.toEuclideanLin (blowUpCandidateProj n G μ) =
      ((blowUp n G).adjEuclideanEigenspace μ).starProjection.toLinearMap := by
    refine LinearMap.ext fun x ↦ ?_
    have hdecomp : x = ((blowUp n G).adjEuclideanEigenspace μ).starProjection x +
        ((blowUp n G).adjEuclideanEigenspace μ)ᗮ.starProjection x :=
      (((blowUp n G).adjEuclideanEigenspace μ).starProjection_add_starProjection_orthogonal x).symm
    have horth_zero : Matrix.toEuclideanLin (blowUpCandidateProj n G μ)
        (((blowUp n G).adjEuclideanEigenspace μ)ᗮ.starProjection x) = 0 := by
      have hsym_lin : (Matrix.toEuclideanLin (blowUpCandidateProj n G μ)).IsSymmetric :=
        Matrix.isSymmetric_toEuclideanLin_iff.mpr (blowUpCandidateProj_isSymm n G μ)
      refine (inner_self_eq_zero (𝕜 := ℝ)).mp ?_
      set y := ((blowUp n G).adjEuclideanEigenspace μ)ᗮ.starProjection x
      have hy_mem : y ∈ ((blowUp n G).adjEuclideanEigenspace μ)ᗮ :=
        Submodule.starProjection_apply_mem _ x
      rw [← hsym_lin]
      exact hy_mem _ (hP_range _)
    conv_lhs => rw [hdecomp]
    rw [map_add, horth_zero, add_zero, hP_fix _ (Submodule.starProjection_apply_mem _ x)]
    rfl
  rw [spectralProj_def, ← hlin, Matrix.toEuclideanLin.symm_apply_apply]

/-- **Equation (`\eqref{sc1}`), nonzero eigenvalues**: For `n ≥ 1` (`[NeZero n]`) and `θ ≠ 0`,
the spectral projection of `blowUp n G` at `n * θ` is `(1 / n) • (J_n ⊗ E_θ(G))`. -/
theorem spectralProj_blowUp_mul_of_ne_zero {n : ℕ} [NeZero n] (G : SimpleGraph V)
    [DecidableRel G.Adj] {θ : ℝ} (hθ : θ ≠ 0) :
    (blowUp n G).spectralProj ((n : ℝ) * θ) =
      ((1 : ℝ) / n) • (allOnesZMod n ℝ ⊗ₖ G.spectralProj θ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [← blowUpCandidateProj_eq_spectralProj G]
  simp [blowUpCandidateProj, mul_ne_zero hn_ne hθ, mul_div_cancel_left₀ θ hn_ne]

/-- **Equation (`\eqref{sc1}`), zero eigenvalue**: For `n ≥ 1` (`[NeZero n]`), the spectral
projection of `blowUp n G` at `0` is `1 - (1 / n) • (J_n ⊗ (1 - E_0(G)))`. -/
theorem spectralProj_blowUp_zero {n : ℕ} [NeZero n] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (blowUp n G).spectralProj 0 =
      1 - ((1 : ℝ) / n) • (allOnesZMod n ℝ ⊗ₖ (1 - G.spectralProj 0)) := by
  rw [← blowUpCandidateProj_eq_spectralProj G]
  simp [blowUpCandidateProj]

/-- For `n ≥ 1` (`[NeZero n]`), `spectralProj (blowUp n G) μ = 0` whenever `μ ≠ 0` and `μ / n`
is not an eigenvalue of `G`. -/
theorem spectralProj_blowUp_eq_zero {n : ℕ} [NeZero n] (G : SimpleGraph V) [DecidableRel G.Adj]
    {μ : ℝ} (hμ0 : μ ≠ 0) (hμ : μ / n ∉ ((G.adjMatrix ℝ).charpoly).roots.toFinset) :
    (blowUp n G).spectralProj μ = 0 := by
  rw [← blowUpCandidateProj_eq_spectralProj G]
  exact blowUpCandidateProj_eq_zero_of_notMem n G hμ0 hμ

/-- **Proposition 2, spectrum**: For `n ≥ 2` and `Nonempty V`, the distinct
eigenvalues of `blowUp n G` are `n * σ(G) ∪ {0}`. -/
theorem roots_charpoly_blowUp {n : ℕ} [NeZero n] (hn : 2 ≤ n) (G : SimpleGraph V)
    [DecidableRel G.Adj] [Nonempty V] :
    (((blowUp n G).adjMatrix ℝ).charpoly).roots.toFinset =
      insert 0 (((G.adjMatrix ℝ).charpoly).roots.toFinset.image fun θ ↦ (n : ℝ) * θ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hdiv_nn : 0 ≤ 1 / (n : ℝ) := by positivity
  have hdiv_le : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
  ext μ
  rw [← not_iff_not, ← (blowUp n G).spectralProj_eq_zero_iff]
  simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
  constructor
  · intro h0
    refine ⟨?_, fun θ hθ heq ↦ ?_⟩
    · rintro rfl
      rw [spectralProj_blowUp_zero G] at h0
      obtain ⟨v⟩ := ‹Nonempty V›
      have hentry := congrArg (fun M : Matrix (ZMod n × V) (ZMod n × V) ℝ ↦ M (0, v) (0, v)) h0
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply,
        Matrix.kroneckerMap_apply, allOnesZMod_apply, one_mul, smul_eq_mul, Matrix.zero_apply]
        at hentry
      have hle : G.spectralProj 0 v v ≤ 1 := G.spectralProj_diag_le_one 0 v
      have hge0 : 0 ≤ G.spectralProj 0 v v := G.spectralProj_diag_nonneg 0 v
      nlinarith
    · subst heq
      by_cases hθ0 : θ = 0
      · subst hθ0
        rw [mul_zero, spectralProj_blowUp_zero G] at h0
        obtain ⟨v⟩ := ‹Nonempty V›
        have hentry := congrArg (fun M : Matrix (ZMod n × V) (ZMod n × V) ℝ ↦ M (0, v) (0, v)) h0
        simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply,
          Matrix.kroneckerMap_apply, allOnesZMod_apply, one_mul, smul_eq_mul, Matrix.zero_apply]
          at hentry
        have hle : G.spectralProj 0 v v ≤ 1 := G.spectralProj_diag_le_one 0 v
        have hge0 : 0 ≤ G.spectralProj 0 v v := G.spectralProj_diag_nonneg 0 v
        nlinarith
      · rw [spectralProj_blowUp_mul_of_ne_zero G hθ0] at h0
        have hproj0 : G.spectralProj θ = 0 := by
          ext u v
          have h := congrArg (fun M : Matrix (ZMod n × V) (ZMod n × V) ℝ ↦ M (0, u) (0, v)) h0
          simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, allOnesZMod_apply, one_mul,
            Matrix.zero_apply, smul_eq_mul] at h
          exact (mul_eq_zero.mp h).resolve_left (by positivity)
        exact ((G.spectralProj_eq_zero_iff θ).mp hproj0) hθ
  · rintro ⟨hμ0, hall⟩
    refine spectralProj_blowUp_eq_zero G hμ0 fun hmem ↦ ?_
    exact hall (μ / n) hmem (mul_div_cancel₀ μ hn_ne)

/-- **Proposition 2, eigenvalue support**: For `n ≥ 2`, `j : ZMod n`, and
`v : V`, `(blowUp n G).eigenvalueSupport (j, v) = n * G.eigenvalueSupport v ∪ {0}`. -/
theorem eigenvalueSupport_blowUp {n : ℕ} [NeZero n] (hn : 2 ≤ n) (G : SimpleGraph V)
    [DecidableRel G.Adj] (j : ZMod n) (v : V) :
    (blowUp n G).eigenvalueSupport (j, v) =
      insert 0 ((G.eigenvalueSupport v).image fun θ ↦ (n : ℝ) * θ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hdiv_nn : 0 ≤ 1 / (n : ℝ) := by positivity
  have hdiv_le : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
  ext μ
  rw [(blowUp n G).mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero]
  simp only [Finset.mem_insert, Finset.mem_image,
    G.mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero]
  by_cases hμ0 : μ = 0
  · subst hμ0
    rw [spectralProj_blowUp_zero G]
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      allOnesZMod_apply, one_mul, smul_eq_mul, true_or, iff_true]
    have hle : G.spectralProj 0 v v ≤ 1 := G.spectralProj_diag_le_one 0 v
    have hge0 : 0 ≤ G.spectralProj 0 v v := G.spectralProj_diag_nonneg 0 v
    have hprod : 1 / (n : ℝ) * (1 - G.spectralProj 0 v v) ≤ 1 / 2 * 1 :=
      mul_le_mul hdiv_le (by linarith) (by linarith) (by norm_num)
    linarith
  · simp only [hμ0, false_or]
    constructor
    · intro hdiag
      have hmem_root : μ ∈ (((blowUp n G).adjMatrix ℝ).charpoly).roots.toFinset :=
        (blowUp n G).eigenvalueSupport_subset_roots (j, v)
          (((blowUp n G).mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero (j, v) μ).mpr hdiag)
      have : Nonempty V := ⟨v⟩
      rw [roots_charpoly_blowUp hn G] at hmem_root
      simp only [Finset.mem_insert, hμ0, false_or, Finset.mem_image] at hmem_root
      obtain ⟨θ, _, rfl⟩ := hmem_root
      have hθ0 : θ ≠ 0 := fun h ↦ hμ0 (by simp [h])
      rw [spectralProj_blowUp_mul_of_ne_zero G hθ0] at hdiag
      simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, allOnesZMod_apply, one_mul,
        smul_eq_mul, mul_ne_zero_iff] at hdiag
      exact ⟨θ, hdiag.2, rfl⟩
    · rintro ⟨θ, hθ_supp, rfl⟩
      have hθ0 : θ ≠ 0 := fun h ↦ hμ0 (by simp [h])
      rw [spectralProj_blowUp_mul_of_ne_zero G hθ0]
      simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, allOnesZMod_apply, one_mul,
        smul_eq_mul, mul_ne_zero_iff]
      exact ⟨by positivity, hθ_supp⟩

/-- **Equation (`\eqref{peq3}`)**: Spectral decomposition of the transition matrix
`(blowUp n G).quantumWalk t` for any `n ≥ 1` (`[NeZero n]`). -/
theorem quantumWalk_blowUp_eq {n : ℕ} [NeZero n] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℝ) :
    (blowUp n G).quantumWalk t =
      (∑ θ ∈ (((G.adjMatrix ℝ).charpoly).roots.toFinset).erase 0,
        Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ) * (t : ℂ)) •
          (((1 : ℂ) / n) • (allOnesZMod n ℂ ⊗ₖ (G.spectralProj θ).map Complex.ofRealHom))) +
      (1 - ((1 : ℂ) / n) •
        (allOnesZMod n ℂ ⊗ₖ (1 - (G.spectralProj 0).map Complex.ofRealHom))) := by
  classical
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  let R := ((G.adjMatrix ℝ).charpoly).roots.toFinset
  have hsub : (blowUp n G).spectrumMultiset.toFinset ⊆ blowUpCandidateSupport n G := by
    intro μ hμ
    rw [(blowUp n G).spectrumMultiset_def, Multiset.mem_toFinset] at hμ
    by_cases hμ0 : μ = 0
    · subst hμ0; exact Finset.mem_insert_self 0 _
    · have hproj_ne : (blowUp n G).spectralProj μ ≠ 0 := by
        rw [ne_eq, (blowUp n G).spectralProj_eq_zero_iff, Multiset.mem_toFinset]
        exact not_not.mpr hμ
      have hdiv_mem : μ / n ∈ R := by
        by_contra hnot
        exact hproj_ne (spectralProj_blowUp_eq_zero G hμ0 hnot)
      exact Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨μ / n, hdiv_mem, mul_div_cancel₀ μ hn_ne⟩)
  rw [(blowUp n G).quantumWalk_eq_sum_spectralProj t]
  have hsum_sup :
      ∑ μ ∈ (blowUp n G).spectrumMultiset.toFinset,
        Complex.exp (Complex.I * (t : ℂ) * (μ : ℂ)) •
          ((blowUp n G).spectralProj μ).map Complex.ofRealHom =
      ∑ μ ∈ blowUpCandidateSupport n G,
        Complex.exp (Complex.I * (t : ℂ) * (μ : ℂ)) •
          ((blowUp n G).spectralProj μ).map Complex.ofRealHom := by
    refine Finset.sum_subset hsub fun μ _ hnot ↦ ?_
    rw [(blowUp n G).spectrumMultiset_def] at hnot
    rw [(blowUp n G).spectralProj_eq_zero_of_notMem hnot]
    simp [Matrix.map_zero]
  have hsplit : blowUpCandidateSupport n G =
      insert 0 ((R.erase 0).image fun θ ↦ (n : ℝ) * θ) := by
    ext μ
    simp only [blowUpCandidateSupport, Finset.mem_insert, Finset.mem_image, Finset.mem_erase, R]
    constructor
    · rintro (rfl | ⟨θ, hθ, rfl⟩)
      · exact Or.inl rfl
      · by_cases hθ0 : θ = 0
        · subst hθ0; exact Or.inl (by simp)
        · exact Or.inr ⟨θ, ⟨hθ0, hθ⟩, rfl⟩
    · rintro (rfl | ⟨θ, ⟨_, hθ⟩, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨θ, hθ, rfl⟩
  have hnotmem : (0 : ℝ) ∉ (R.erase 0).image (fun θ ↦ (n : ℝ) * θ) := by simp [hn_ne]
  have hinj : Set.InjOn (fun θ : ℝ ↦ (n : ℝ) * θ) (R.erase 0 : Set ℝ) :=
    fun _ _ _ _ h ↦ mul_left_cancel₀ hn_ne h
  rw [hsum_sup, hsplit, Finset.sum_insert hnotmem, Finset.sum_image hinj, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun θ hθ ↦ ?_
    have hθ0 : θ ≠ 0 := (Finset.mem_erase.mp hθ).1
    rw [spectralProj_blowUp_mul_of_ne_zero G hθ0]
    ext ⟨l, u⟩ ⟨m, v⟩
    simp only [Matrix.smul_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
      Matrix.kroneckerMap_apply, allOnesZMod_apply, one_mul, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
    have hexp : Complex.I * (t : ℂ) * ((n : ℂ) * (θ : ℂ)) =
        Complex.I * (n : ℂ) * (θ : ℂ) * (t : ℂ) := by ring
    rw [hexp]
  · rw [spectralProj_blowUp_zero G]
    ext ⟨l, u⟩ ⟨m, v⟩
    by_cases hlm : (l, u) = (m, v)
    · cases hlm
      simp [allOnesZMod_apply]
    · by_cases huv : u = v
      · subst huv
        simp [Matrix.one_apply_ne hlm, allOnesZMod_apply]
      · simp [Matrix.one_apply_ne hlm, Matrix.one_apply_ne huv, allOnesZMod_apply]

/-- **Equation (`\eqref{peq3}`), zero not an eigenvalue**: Spectral decomposition of
`(blowUp n G).quantumWalk t` when `0` is not an eigenvalue of `G`. -/
theorem quantumWalk_blowUp_eq_of_zero_notMem {n : ℕ} [NeZero n] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h0 : (0 : ℝ) ∉ ((G.adjMatrix ℝ).charpoly).roots.toFinset) (t : ℝ) :
    (blowUp n G).quantumWalk t =
      (∑ θ ∈ ((G.adjMatrix ℝ).charpoly).roots.toFinset,
        Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ) * (t : ℂ)) •
          (((1 : ℂ) / n) • (allOnesZMod n ℂ ⊗ₖ (G.spectralProj θ).map Complex.ofRealHom))) +
      (1 - ((1 : ℂ) / n) • (allOnesZMod n ℂ ⊗ₖ (1 : Matrix V V ℂ))) := by
  rw [quantumWalk_blowUp_eq, Finset.erase_eq_of_notMem h0, G.spectralProj_eq_zero_of_notMem h0]
  simp [Matrix.map_zero]

/-- **Equation (`\eqref{eq3}`)**: For `n ≥ 2` and distinct copies `l ≠ m` in `ZMod n`, the
transition matrix entry between `(l, u)` and `(m, u)` in `blowUp n G` is
`(1 / n) * ∑ θ ∈ G.eigenvalueSupport u, (exp(i n θ t) - 1) * E_θ(u, u)`. -/
theorem quantumWalk_blowUp_apply_of_ne {n : ℕ} [NeZero n] (hn : 2 ≤ n) (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℝ) {l m : ZMod n} (hlm : l ≠ m) (u : V) :
    (blowUp n G).quantumWalk t (l, u) (m, u) =
      ((1 : ℂ) / n) * ∑ θ ∈ G.eigenvalueSupport u,
        (Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ) * (t : ℂ)) - 1) *
          (G.spectralProj θ u u : ℂ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [(blowUp n G).quantumWalk_apply_eq_sum_eigenvalueSupport, eigenvalueSupport_blowUp hn G l u]
  let S0 := (G.eigenvalueSupport u).erase 0
  have hsplit : insert (0 : ℝ) ((G.eigenvalueSupport u).image fun θ ↦ (n : ℝ) * θ) =
      insert (0 : ℝ) (S0.image fun θ ↦ (n : ℝ) * θ) := by
    ext x
    simp only [S0, Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨θ, hθ, rfl⟩)
      · exact Or.inl rfl
      · by_cases hθ0 : θ = 0
        · subst hθ0; exact Or.inl (by simp)
        · exact Or.inr ⟨θ, ⟨hθ0, hθ⟩, rfl⟩
    · rintro (rfl | ⟨θ, ⟨_, hθ⟩, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨θ, hθ, rfl⟩
  have hnotmem : (0 : ℝ) ∉ S0.image (fun θ ↦ (n : ℝ) * θ) := by simp [S0, hn_ne]
  have hinj : Set.InjOn (fun θ : ℝ ↦ (n : ℝ) * θ) (S0 : Set ℝ) :=
    fun _ _ _ _ h ↦ mul_left_cancel₀ hn_ne h
  rw [hsplit, Finset.sum_insert hnotmem, Finset.sum_image hinj]
  have h0_term :
      Complex.exp (Complex.I * (t : ℂ) * ((0 : ℝ) : ℂ)) *
        ((blowUp n G).spectralProj 0 (l, u) (m, u) : ℂ) =
      ((1 : ℂ) / n) * ((G.spectralProj 0 u u : ℂ) - 1) := by
    rw [spectralProj_blowUp_zero G]
    have hneq : ((l, u) : ZMod n × V) ≠ (m, u) := fun h ↦ hlm (congrArg Prod.fst h)
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, Matrix.sub_apply,
      Matrix.one_apply_ne hneq, zero_sub, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      allOnesZMod_apply, one_mul, Matrix.one_apply_eq, smul_eq_mul, Complex.ofReal_neg,
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast,
      Complex.ofReal_sub]
    ring
  have hnz_term : ∀ θ ∈ S0,
      Complex.exp (Complex.I * (t : ℂ) * (((n : ℝ) * θ : ℝ) : ℂ)) *
        ((blowUp n G).spectralProj ((n : ℝ) * θ) (l, u) (m, u) : ℂ) =
      ((1 : ℂ) / n) *
        (Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ) * (t : ℂ)) * (G.spectralProj θ u u : ℂ)) := by
    intro θ hθ
    have hθ0 : θ ≠ 0 := (Finset.mem_erase.mp hθ).1
    rw [spectralProj_blowUp_mul_of_ne_zero G hθ0]
    simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, allOnesZMod_apply, one_mul,
      smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_natCast]
    have hexp_eq : Complex.I * (t : ℂ) * ((n : ℂ) * (θ : ℂ)) =
        Complex.I * (n : ℂ) * (θ : ℂ) * (t : ℂ) := by ring
    rw [hexp_eq]
    ring
  rw [h0_term, Finset.sum_congr rfl hnz_term, ← Finset.mul_sum]
  have hsum_er :
      ∑ θ ∈ S0,
        Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ) * (t : ℂ)) * (G.spectralProj θ u u : ℂ) =
      (∑ θ ∈ G.eigenvalueSupport u,
        Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ) * (t : ℂ)) * (G.spectralProj θ u u : ℂ)) -
        (G.spectralProj 0 u u : ℂ) := by
    by_cases h0 : (0 : ℝ) ∈ G.eigenvalueSupport u
    · have h1 := Finset.add_sum_erase (G.eigenvalueSupport u)
        (fun θ ↦ Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ) * (t : ℂ)) *
          (G.spectralProj θ u u : ℂ)) h0
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul] at h1
      exact eq_sub_of_add_eq' h1
    · have hS0 : S0 = G.eigenvalueSupport u := Finset.erase_eq_of_notMem h0
      have hp0 : G.spectralProj 0 u u = 0 := by
        by_contra hne
        exact h0 ((G.mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero u 0).mpr hne)
      rw [hS0, hp0, Complex.ofReal_zero, sub_zero]
  have hsum_diag : ∑ θ ∈ G.eigenvalueSupport u, (G.spectralProj θ u u : ℂ) = 1 := by
    exact_mod_cast G.sum_spectralProj_eigenvalueSupport_diag u
  rw [hsum_er]
  have hrhs :
      ∑ θ ∈ G.eigenvalueSupport u,
        (Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ) * (t : ℂ)) - 1) *
          (G.spectralProj θ u u : ℂ) =
      (∑ θ ∈ G.eigenvalueSupport u,
        Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ) * (t : ℂ)) *
          (G.spectralProj θ u u : ℂ)) - 1 := by
    simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, hsum_diag]
  rw [hrhs]
  ring

/-- Diagonal transition matrix entry `(blowUp n G).quantumWalk t (j, u) (j, u)` for `n ≥ 2`. -/
theorem quantumWalk_blowUp_apply_diag {n : ℕ} [NeZero n] (hn : 2 ≤ n) (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℝ) (j : ZMod n) (u : V) :
    (blowUp n G).quantumWalk t (j, u) (j, u) =
      1 + ((1 : ℂ) / n) * ∑ θ ∈ G.eigenvalueSupport u,
        (Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ) * (t : ℂ)) - 1) *
          (G.spectralProj θ u u : ℂ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [(blowUp n G).quantumWalk_apply_eq_sum_eigenvalueSupport, eigenvalueSupport_blowUp hn G j u]
  let S0 := (G.eigenvalueSupport u).erase 0
  have hsplit : insert (0 : ℝ) ((G.eigenvalueSupport u).image fun θ ↦ (n : ℝ) * θ) =
      insert (0 : ℝ) (S0.image fun θ ↦ (n : ℝ) * θ) := by
    ext x
    simp only [S0, Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨θ, hθ, rfl⟩)
      · exact Or.inl rfl
      · by_cases hθ0 : θ = 0
        · subst hθ0; exact Or.inl (by simp)
        · exact Or.inr ⟨θ, ⟨hθ0, hθ⟩, rfl⟩
    · rintro (rfl | ⟨θ, ⟨_, hθ⟩, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨θ, hθ, rfl⟩
  have hnotmem : (0 : ℝ) ∉ S0.image (fun θ ↦ (n : ℝ) * θ) := by simp [S0, hn_ne]
  have hinj : Set.InjOn (fun θ : ℝ ↦ (n : ℝ) * θ) (S0 : Set ℝ) :=
    fun _ _ _ _ h ↦ mul_left_cancel₀ hn_ne h
  rw [hsplit, Finset.sum_insert hnotmem, Finset.sum_image hinj]
  have h0_term :
      Complex.exp (Complex.I * (t : ℂ) * ((0 : ℝ) : ℂ)) *
        ((blowUp n G).spectralProj 0 (j, u) (j, u) : ℂ) =
      1 + ((1 : ℂ) / n) * ((G.spectralProj 0 u u : ℂ) - 1) := by
    rw [spectralProj_blowUp_zero G]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, Matrix.sub_apply,
      Matrix.one_apply_eq, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      allOnesZMod_apply, one_mul, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast]
    ring
  have hnz_term : ∀ θ ∈ S0,
      Complex.exp (Complex.I * (t : ℂ) * (((n : ℝ) * θ : ℝ) : ℂ)) *
        ((blowUp n G).spectralProj ((n : ℝ) * θ) (j, u) (j, u) : ℂ) =
      ((1 : ℂ) / n) *
        (Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ) * (t : ℂ)) * (G.spectralProj θ u u : ℂ)) := by
    intro θ hθ
    have hθ0 : θ ≠ 0 := (Finset.mem_erase.mp hθ).1
    rw [spectralProj_blowUp_mul_of_ne_zero G hθ0]
    simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, allOnesZMod_apply, one_mul,
      smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_natCast]
    have hexp_eq : Complex.I * (t : ℂ) * ((n : ℂ) * (θ : ℂ)) =
        Complex.I * (n : ℂ) * (θ : ℂ) * (t : ℂ) := by ring
    rw [hexp_eq]
    ring
  rw [h0_term, Finset.sum_congr rfl hnz_term, ← Finset.mul_sum]
  have hsum_er :
      ∑ θ ∈ S0,
        Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ) * (t : ℂ)) * (G.spectralProj θ u u : ℂ) =
      (∑ θ ∈ G.eigenvalueSupport u,
        Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ) * (t : ℂ)) * (G.spectralProj θ u u : ℂ)) -
        (G.spectralProj 0 u u : ℂ) := by
    by_cases h0 : (0 : ℝ) ∈ G.eigenvalueSupport u
    · have h1 := Finset.add_sum_erase (G.eigenvalueSupport u)
        (fun θ ↦ Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ) * (t : ℂ)) *
          (G.spectralProj θ u u : ℂ)) h0
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul] at h1
      exact eq_sub_of_add_eq' h1
    · have hS0 : S0 = G.eigenvalueSupport u := Finset.erase_eq_of_notMem h0
      have hp0 : G.spectralProj 0 u u = 0 := by
        by_contra hne
        exact h0 ((G.mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero u 0).mpr hne)
      rw [hS0, hp0, Complex.ofReal_zero, sub_zero]
  have hsum_diag : ∑ θ ∈ G.eigenvalueSupport u, (G.spectralProj θ u u : ℂ) = 1 := by
    exact_mod_cast G.sum_spectralProj_eigenvalueSupport_diag u
  rw [hsum_er]
  have hrhs :
      ∑ θ ∈ G.eigenvalueSupport u,
        (Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ) * (t : ℂ)) - 1) *
          (G.spectralProj θ u u : ℂ) =
      (∑ θ ∈ G.eigenvalueSupport u,
        Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ) * (t : ℂ)) *
          (G.spectralProj θ u u : ℂ)) - 1 := by
    simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, hsum_diag]
  rw [hrhs]
  ring

end SpectralDecomposition

end BlowUpSpectral

end Papers.arxiv_2308_13887
