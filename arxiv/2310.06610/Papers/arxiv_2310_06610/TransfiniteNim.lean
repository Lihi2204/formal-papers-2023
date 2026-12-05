module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun-ichi Kimura, Takahiro Yamashita, "On
   variations of Yama Nim and Triangular Nim", arXiv:2310.06610,
   https://arxiv.org/abs/2310.06610v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_06610.Preliminaries
public import PaperLib.Combinatorics.ImpartialGame.Wythoff
public import PaperLib.SetTheory.Ordinal.CantorNormalForm
public import PaperLib.SetTheory.Ordinal.Hessenberg

/-!
# Transfinite Wythoff Nim, Transfinite Yama Nim, and Transfinite Triangular Nim

Formalizes Section 7 (`Transfinite Nim`, `main.tex` lines 443–469) of *On variations of Yama Nim
and Triangular Nim* (`arXiv:2310.06610`) over `Ordinal.{u}` under standard Lean axioms.

## Source correspondence & errata

- Definition (`main.tex:449-460`) and termination (`main.tex:462`):
  `transfiniteWythoffLiteralAdj` and `not_wellFounded_transfiniteWythoffLiteral` record the
  unbounded diagonal clause `α + β' = β + α'` (`main.tex:450`), which has a self-loop at `(0, 0)`.
  Adding `α' # β' < α # β` (equivalent to `α' < α ∧ β' < β`) yields well-founded
  `transfiniteWythoff`, alongside `transfiniteYama` and `transfiniteTriangular`.
- Wythoff theorem (`main.tex:464`): `transfiniteWythoffPSet`, `transfiniteWythoffPSet_support_eq`,
  and `thm_transfiniteWythoff` (correcting the `ω^{a_s}` typo for `ω^{b_s}`).
- Yama/Triangular theorem (`main.tex:465`): `transfiniteYamaLitP` omits `α = β`, disproved for
  both games at the sink `(0, 0)` and the non-sink limit diagonal `(ω, ω)`
  (`not_thm_transfiniteYama_literal`, `not_thm_transfiniteTriangular_literal`). Restoring `α = β`
  (`transfiniteDiffLeOne`) yields `thm_transfiniteYama_repaired` and
  `thm_transfiniteTriangular_repaired`.
-/

public section

namespace Papers.arxiv_2310_06610

open Function

universe u

/-! ### 1. Literal non-well-foundedness of the unbounded diagonal Wythoff move -/

section LiteralNonWellFounded

/-- Literal adjacency for transfinite Wythoff Nim without a natural-sum descent bound on the
diagonal disjunct `Ordinal.nadd p.1 q.2 = Ordinal.nadd p.2 q.1`. -/
def transfiniteWythoffLiteralAdj (p q : Ordinal.{u} × Ordinal.{u}) : Prop :=
  (q.1 < p.1 ∧ q.2 = p.2) ∨ (q.1 = p.1 ∧ q.2 < p.2) ∨
    Ordinal.nadd p.1 q.2 = Ordinal.nadd p.2 q.1

/-- Definitional unfolding of `transfiniteWythoffLiteralAdj`. -/
lemma transfiniteWythoffLiteralAdj_def :
    transfiniteWythoffLiteralAdj.{u} = fun p q : Ordinal.{u} × Ordinal.{u} ↦
      (q.1 < p.1 ∧ q.2 = p.2) ∨ (q.1 = p.1 ∧ q.2 < p.2) ∨
        Ordinal.nadd p.1 q.2 = Ordinal.nadd p.2 q.1 := by rfl

/-- Adjacency characterization for `transfiniteWythoffLiteralAdj`. -/
@[simp]
theorem transfiniteWythoffLiteralAdj_iff {p q : Ordinal.{u} × Ordinal.{u}} :
    transfiniteWythoffLiteralAdj p q ↔
      (q.1 < p.1 ∧ q.2 = p.2) ∨ (q.1 = p.1 ∧ q.2 < p.2) ∨
        Ordinal.nadd p.1 q.2 = Ordinal.nadd p.2 q.1 := Iff.rfl

/-- Under `transfiniteWythoffLiteralAdj`, the position `(0, 0)` has a self-loop. -/
theorem transfiniteWythoffLiteralAdj_zero_self : transfiniteWythoffLiteralAdj (0, 0) (0, 0) :=
  Or.inr (Or.inr rfl)

/-- The reverse relation of `transfiniteWythoffLiteralAdj` is not well-founded (`(0, 0)` loops). -/
theorem not_wellFounded_transfiniteWythoffLiteral :
    ¬ WellFounded (flip transfiniteWythoffLiteralAdj.{u}) := by
  intro hwf
  have hne : ∀ p : Ordinal.{u} × Ordinal.{u}, p ≠ (0, 0) := fun p ↦ by
    induction p using hwf.induction with
    | h p ih => rintro rfl; exact ih (0, 0) transfiniteWythoffLiteralAdj_zero_self rfl
  exact hne (0, 0) rfl

end LiteralNonWellFounded

/-! ### 2. Transfinite Wythoff Nim -/

section TransfiniteWythoff

/-- **Transfinite Wythoff Nim** on `Ordinal.{u} × Ordinal.{u}`: moves `(α, β)` to `(α', β)`
(`α' < α`), `(α, β')` (`β' < β`), or `(α', β')` with `Ordinal.nadd α β' = Ordinal.nadd β α'`
and `Ordinal.nadd α' β' < Ordinal.nadd α β`. -/
def transfiniteWythoff : Digraph (Ordinal.{u} × Ordinal.{u}) where
  Adj p q :=
    (q.1 < p.1 ∧ q.2 = p.2) ∨ (q.1 = p.1 ∧ q.2 < p.2) ∨
      (Ordinal.nadd p.1 q.2 = Ordinal.nadd p.2 q.1 ∧
        Ordinal.nadd q.1 q.2 < Ordinal.nadd p.1 p.2)

/-- Definitional unfolding of `transfiniteWythoff`. -/
lemma transfiniteWythoff_def :
    transfiniteWythoff.{u} =
      ⟨fun p q : Ordinal.{u} × Ordinal.{u} ↦
        (q.1 < p.1 ∧ q.2 = p.2) ∨ (q.1 = p.1 ∧ q.2 < p.2) ∨
          (Ordinal.nadd p.1 q.2 = Ordinal.nadd p.2 q.1 ∧
            Ordinal.nadd q.1 q.2 < Ordinal.nadd p.1 p.2)⟩ := by rfl

/-- Adjacency characterization for `transfiniteWythoff`. -/
@[simp]
theorem transfiniteWythoff_adj_iff {p q : Ordinal.{u} × Ordinal.{u}} :
    transfiniteWythoff.Adj p q ↔
      (q.1 < p.1 ∧ q.2 = p.2) ∨ (q.1 = p.1 ∧ q.2 < p.2) ∨
        (Ordinal.nadd p.1 q.2 = Ordinal.nadd p.2 q.1 ∧
          Ordinal.nadd q.1 q.2 < Ordinal.nadd p.1 p.2) := Iff.rfl

/-- Under `Ordinal.nadd α β' = Ordinal.nadd β α'`, `Ordinal.nadd α' β' < Ordinal.nadd α β` is
equivalent to `α' < α ∧ β' < β`. -/
theorem transfiniteWythoff_diag_iff {p q : Ordinal.{u} × Ordinal.{u}} :
    (Ordinal.nadd p.1 q.2 = Ordinal.nadd p.2 q.1 ∧
        Ordinal.nadd q.1 q.2 < Ordinal.nadd p.1 p.2) ↔
      (q.1 < p.1 ∧ q.2 < p.2 ∧ Ordinal.nadd p.1 q.2 = Ordinal.nadd p.2 q.1) := by
  refine ⟨fun ⟨heq, hsum⟩ ↦ ⟨?_, ?_, heq⟩, fun ⟨h1, h2, heq⟩ ↦
      ⟨heq, Ordinal.nadd_lt_nadd_of_lt_of_le h1 h2.le⟩⟩
  · by_contra! hle
    have h1 := (Ordinal.strictMono_nadd_left p.2).monotone hle
    rw [Ordinal.nadd_comm q.1 p.2, ← heq] at h1
    exact hle.not_gt ((Ordinal.nadd_lt_nadd_iff_right q.2).mp (hsum.trans_le h1))
  · by_contra! hle
    have h1 := (Ordinal.strictMono_nadd_right p.1).monotone hle
    rw [heq, Ordinal.nadd_comm p.2 q.1] at h1
    exact hle.not_gt ((Ordinal.nadd_lt_nadd_iff_left q.1).mp (hsum.trans_le h1))

/-- Coordinatewise adjacency characterization for `transfiniteWythoff`. -/
theorem transfiniteWythoff_adj_iff' {p q : Ordinal.{u} × Ordinal.{u}} :
    transfiniteWythoff.Adj p q ↔
      (q.1 < p.1 ∧ q.2 = p.2) ∨ (q.1 = p.1 ∧ q.2 < p.2) ∨
        (q.1 < p.1 ∧ q.2 < p.2 ∧ Ordinal.nadd p.1 q.2 = Ordinal.nadd p.2 q.1) := by
  rw [transfiniteWythoff_adj_iff, transfiniteWythoff_diag_iff]

/-- Every move in `transfiniteWythoff` strictly decreases `Ordinal.nadd p.1 p.2`. -/
theorem nadd_lt_nadd_of_transfiniteWythoff_adj {p q : Ordinal.{u} × Ordinal.{u}}
    (h : transfiniteWythoff.Adj p q) : Ordinal.nadd q.1 q.2 < Ordinal.nadd p.1 p.2 := by
  rcases transfiniteWythoff_adj_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, hsum⟩
  · rw [h2]; exact (Ordinal.nadd_lt_nadd_iff_right p.2).mpr h1
  · rw [h1]; exact (Ordinal.nadd_lt_nadd_iff_left p.1).mpr h2
  · exact hsum

/-- The reverse move relation of `transfiniteWythoff` is well-founded via `Ordinal.nadd`. -/
theorem transfiniteWythoff_wellFounded_flip : WellFounded (flip transfiniteWythoff.{u}.Adj) :=
  Subrelation.wf nadd_lt_nadd_of_transfiniteWythoff_adj
    (InvImage.wf (fun p : Ordinal.{u} × Ordinal.{u} ↦ Ordinal.nadd p.1 p.2) wellFounded_lt)

private lemma transfiniteWythoff_adj_swap {p q : Ordinal.{u} × Ordinal.{u}}
    (h : transfiniteWythoff.Adj p q) : transfiniteWythoff.Adj p.swap q.swap := by
  rcases transfiniteWythoff_adj_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨heq, hsum⟩
  · exact transfiniteWythoff_adj_iff.mpr (.inr (.inl ⟨h2, h1⟩))
  · exact transfiniteWythoff_adj_iff.mpr (.inl ⟨h2, h1⟩)
  · refine transfiniteWythoff_adj_iff.mpr (.inr (.inr ⟨heq.symm, ?_⟩))
    simpa only [Prod.fst_swap, Prod.snd_swap, Ordinal.nadd_comm] using hsum

/-- Coordinate transposition `(α, β) ↦ (β, α)` as an automorphism of `transfiniteWythoff`. -/
def transfiniteWythoff_swapIso : transfiniteWythoff.{u}.Iso transfiniteWythoff.{u} where
  toEquiv := Equiv.prodComm Ordinal.{u} Ordinal.{u}
  map_rel_iff' := ⟨transfiniteWythoff_adj_swap, transfiniteWythoff_adj_swap⟩

/-- Evaluation of `transfiniteWythoff_swapIso` on `p`. -/
@[simp]
theorem transfiniteWythoff_swapIso_apply (p : Ordinal.{u} × Ordinal.{u}) :
    transfiniteWythoff_swapIso p = p.swap := by rfl

/-- Evaluation of `transfiniteWythoff_swapIso.symm` on `p`. -/
@[simp]
theorem transfiniteWythoff_swapIso_symm_apply (p : Ordinal.{u} × Ordinal.{u}) :
    transfiniteWythoff_swapIso.symm p = p.swap := by rfl

/-- Candidate P-position set for `transfiniteWythoff`: pairs `(α, β)` with
`(Ordinal.cnfCoeff α e, Ordinal.cnfCoeff β e) ∈ Digraph.wythoffPairs` for all `e`. -/
def transfiniteWythoffPSet : Set (Ordinal.{u} × Ordinal.{u}) :=
  {p | ∀ e : Ordinal.{u},
    (Ordinal.cnfCoeff p.1 e, Ordinal.cnfCoeff p.2 e) ∈ Digraph.wythoffPairs}

/-- Definitional unfolding of `transfiniteWythoffPSet`. -/
lemma transfiniteWythoffPSet_def :
    transfiniteWythoffPSet.{u} =
      {p : Ordinal.{u} × Ordinal.{u} | ∀ e : Ordinal.{u},
        (Ordinal.cnfCoeff p.1 e, Ordinal.cnfCoeff p.2 e) ∈ Digraph.wythoffPairs} := by rfl

/-- Membership characterization for `transfiniteWythoffPSet`. -/
@[simp]
theorem mem_transfiniteWythoffPSet_iff {p : Ordinal.{u} × Ordinal.{u}} :
    p ∈ transfiniteWythoffPSet ↔
      ∀ e : Ordinal.{u},
        (Ordinal.cnfCoeff p.1 e, Ordinal.cnfCoeff p.2 e) ∈ Digraph.wythoffPairs := Iff.rfl

/-- Swapping coordinates preserves membership in `transfiniteWythoffPSet`. -/
theorem swap_mem_transfiniteWythoffPSet_iff {p : Ordinal.{u} × Ordinal.{u}} :
    p.swap ∈ transfiniteWythoffPSet ↔ p ∈ transfiniteWythoffPSet := by
  simp only [mem_transfiniteWythoffPSet_iff, Prod.fst_swap, Prod.snd_swap]
  exact ⟨fun h e ↦ Digraph.swap_mem_wythoffPairs_iff.mp (h e),
    fun h e ↦ Digraph.swap_mem_wythoffPairs_iff.mpr (h e)⟩

private lemma zero_zero_mem_wythoffPairs : (0, 0) ∈ Digraph.wythoffPairs :=
  Digraph.mem_wythoffPairs_iff.mpr ⟨0, .inl (by simp)⟩

private lemma wythoffPairs_fst_eq_zero_iff {a b : ℕ} (h : (a, b) ∈ Digraph.wythoffPairs) :
    a = 0 ↔ b = 0 := by
  obtain ⟨n, heq | heq⟩ := Digraph.mem_wythoffPairs_iff.mp h <;>
  · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    simp [Digraph.wythoffLower_strictMono.injective.eq_iff' Digraph.wythoffLower_zero,
      Digraph.wythoffUpper_strictMono.injective.eq_iff' Digraph.wythoffUpper_zero]

/-- Pairs in `transfiniteWythoffPSet` share the same CNF exponent support. -/
theorem transfiniteWythoffPSet_support_eq {p : Ordinal.{u} × Ordinal.{u}}
    (hp : p ∈ transfiniteWythoffPSet) :
    (Ordinal.cnfCoeff p.1).support = (Ordinal.cnfCoeff p.2).support := by
  ext e
  simp only [Finsupp.mem_support_iff, ne_eq,
    wythoffPairs_fst_eq_zero_iff (mem_transfiniteWythoffPSet_iff.mp hp e)]

/-- Support-and-coefficient characterization of `transfiniteWythoffPSet`. -/
theorem mem_transfiniteWythoffPSet_iff_support_eq {p : Ordinal.{u} × Ordinal.{u}} :
    p ∈ transfiniteWythoffPSet ↔
      (Ordinal.cnfCoeff p.1).support = (Ordinal.cnfCoeff p.2).support ∧
        ∀ e ∈ (Ordinal.cnfCoeff p.1).support,
          (Ordinal.cnfCoeff p.1 e, Ordinal.cnfCoeff p.2 e) ∈ Digraph.wythoffPairs := by
  refine ⟨fun hp ↦ ⟨transfiniteWythoffPSet_support_eq hp, fun e _ ↦
    mem_transfiniteWythoffPSet_iff.mp hp e⟩, fun ⟨hsupp, hmem⟩ e ↦ ?_⟩
  by_cases he : e ∈ (Ordinal.cnfCoeff p.1).support
  · exact hmem e he
  · rw [Finsupp.notMem_support_iff.mp he, Finsupp.notMem_support_iff.mp (hsupp ▸ he)]
    exact zero_zero_mem_wythoffPairs

private lemma transfiniteWythoff_stable :
    ∀ ⦃p q : Ordinal.{u} × Ordinal.{u}⦄, p ∈ transfiniteWythoffPSet →
      transfiniteWythoff.Adj p q → q ∉ transfiniteWythoffPSet := by
  rintro ⟨α, β⟩ ⟨α', β'⟩ hp hadj hq
  rw [mem_transfiniteWythoffPSet_iff] at hp hq; dsimp only at hp hq
  rcases transfiniteWythoff_adj_iff'.mp hadj with ⟨hα, hβ⟩ | ⟨hα, hβ⟩ | ⟨hα, _, heq⟩
  · dsimp only at hα hβ
    obtain ⟨e₀, he₀, _⟩ := Ordinal.lt_iff_exists_cnfCoeff_lt.mp hα
    exact Digraph.wythoffPairs_internal_stability (hp e₀) (Digraph.wythoff_adj_iff.mpr
      (.inl (Digraph.mem_wythoffHorizMoves_iff.mpr ⟨he₀, by rw [hβ]⟩))) (hq e₀)
  · dsimp only at hα hβ
    obtain ⟨e₀, he₀, _⟩ := Ordinal.lt_iff_exists_cnfCoeff_lt.mp hβ
    exact Digraph.wythoffPairs_internal_stability (hp e₀) (Digraph.wythoff_adj_iff.mpr
      (.inr (.inl (Digraph.mem_wythoffVertMoves_iff.mpr ⟨by rw [hα], he₀⟩)))) (hq e₀)
  · dsimp only at hα heq
    obtain ⟨e₀, he₀, _⟩ := Ordinal.lt_iff_exists_cnfCoeff_lt.mp hα
    have hcoeff : Ordinal.cnfCoeff α e₀ + Ordinal.cnfCoeff β' e₀ =
        Ordinal.cnfCoeff β e₀ + Ordinal.cnfCoeff α' e₀ := by
      simpa only [Ordinal.cnfCoeff_nadd, Finsupp.add_apply] using
        congrArg (fun x ↦ Ordinal.cnfCoeff x e₀) heq
    exact Digraph.wythoffPairs_internal_stability (hp e₀) (Digraph.wythoff_adj_iff.mpr
      (.inr (.inr (Digraph.mem_wythoffDiagMoves_iff.mpr
        ⟨Ordinal.cnfCoeff α e₀ - Ordinal.cnfCoeff α' e₀, by omega, by omega, by omega⟩)))) (hq e₀)

private lemma exists_wythoffPartner (b : ℕ) :
    ∃ a : ℕ, (a, b) ∈ Digraph.wythoffPairs ∧ (b = 0 → a = 0) := by
  rcases eq_or_ne b 0 with rfl | hb
  · exact ⟨0, zero_zero_mem_wythoffPairs, fun _ ↦ rfl⟩
  · have hb_mem : b ∈ Set.range Digraph.wythoffLower ∪ Set.range Digraph.wythoffUpper := by
      rw [Digraph.range_wythoffLower_union_range_wythoffUpper]; exact Set.mem_univ b
    rcases hb_mem with ⟨n, hn⟩ | ⟨n, hn⟩
    · exact ⟨Digraph.wythoffUpper n,
        Digraph.mem_wythoffPairs_iff.mpr ⟨n, .inr (Prod.ext rfl hn.symm)⟩, fun h ↦ absurd h hb⟩
    · exact ⟨Digraph.wythoffLower n,
        Digraph.mem_wythoffPairs_iff.mpr ⟨n, .inl (Prod.ext rfl hn.symm)⟩, fun h ↦ absurd h hb⟩

private noncomputable def wythoffPartner (b : ℕ) : ℕ :=
  Classical.choose (exists_wythoffPartner b)

private lemma wythoffPartner_mem (b : ℕ) : (wythoffPartner b, b) ∈ Digraph.wythoffPairs :=
  (Classical.choose_spec (exists_wythoffPartner b)).1

private lemma wythoffPartner_zero : wythoffPartner 0 = 0 :=
  (Classical.choose_spec (exists_wythoffPartner 0)).2 rfl

private noncomputable def diagWythoffPair (a b : ℕ) : ℕ × ℕ :=
  if a ≤ b then (Digraph.wythoffLower (b - a), Digraph.wythoffUpper (b - a))
  else (Digraph.wythoffUpper (a - b), Digraph.wythoffLower (a - b))

private lemma diagWythoffPair_mem (a b : ℕ) : diagWythoffPair a b ∈ Digraph.wythoffPairs := by
  dsimp only [diagWythoffPair]; split_ifs
  · exact Digraph.mem_wythoffPairs_iff.mpr ⟨b - a, .inl rfl⟩
  · exact Digraph.mem_wythoffPairs_iff.mpr ⟨a - b, .inr rfl⟩

private lemma diagWythoffPair_eq (a b : ℕ) :
    a + (diagWythoffPair a b).2 = b + (diagWythoffPair a b).1 := by
  dsimp only [diagWythoffPair]; split_ifs
  · have hup := Digraph.wythoffUpper_eq_add (b - a); dsimp only; omega
  · have hup := Digraph.wythoffUpper_eq_add (a - b); dsimp only; omega

private lemma diagWythoffPair_zero_zero : diagWythoffPair 0 0 = (0, 0) := by
  simp [diagWythoffPair, Digraph.wythoffLower_zero, Digraph.wythoffUpper_zero]

private noncomputable def cnfPatch (α β e₀ : Ordinal.{u}) (c : ℕ) (g : ℕ → ℕ → ℕ)
    (hg0 : g 0 0 = 0) : Ordinal.{u} :=
  let _ := Classical.propDecidable
  Ordinal.cnfEval <| Finsupp.onFinset
    (insert e₀ ((Ordinal.cnfCoeff α).support ∪ (Ordinal.cnfCoeff β).support))
    (fun e ↦ if e₀ < e then Ordinal.cnfCoeff α e
      else if e = e₀ then c else g (Ordinal.cnfCoeff α e) (Ordinal.cnfCoeff β e))
    fun e hne ↦ by
      by_contra hes
      simp only [Finset.mem_insert, Finset.mem_union, Finsupp.mem_support_iff, ne_eq, not_or,
        Decidable.not_not] at hes
      rcases hes with ⟨hne0, hα0, hβ0⟩
      apply hne
      split_ifs
      · exact hα0
      · rw [hα0, hβ0, hg0]

private lemma cnfCoeff_cnfPatch (α β e₀ : Ordinal.{u}) (c : ℕ) (g : ℕ → ℕ → ℕ)
    (hg0 : g 0 0 = 0) (e : Ordinal.{u}) :
    Ordinal.cnfCoeff (cnfPatch α β e₀ c g hg0) e =
      if e₀ < e then Ordinal.cnfCoeff α e
      else if e = e₀ then c else g (Ordinal.cnfCoeff α e) (Ordinal.cnfCoeff β e) := by
  classical
  simp only [cnfPatch, Ordinal.cnfCoeff_cnfEval, Finsupp.onFinset_apply]
  split_ifs <;> rfl

private lemma cnfPatch_lt {α β e₀ : Ordinal.{u}} {c : ℕ} {g : ℕ → ℕ → ℕ} (hg0 : g 0 0 = 0)
    (hlt : c < Ordinal.cnfCoeff α e₀) : cnfPatch α β e₀ c g hg0 < α :=
  Ordinal.lt_iff_exists_cnfCoeff_lt.mpr
    ⟨e₀, by simp [cnfCoeff_cnfPatch, hlt], fun e he ↦ by simp [cnfCoeff_cnfPatch, he]⟩

private lemma transfiniteWythoff_dom_horiz {α β e₀ : Ordinal.{u}} {A' : ℕ}
    (hhi : ∀ e > e₀, (Ordinal.cnfCoeff α e, Ordinal.cnfCoeff β e) ∈ Digraph.wythoffPairs)
    (hlt : A' < Ordinal.cnfCoeff α e₀)
    (hpair : (A', Ordinal.cnfCoeff β e₀) ∈ Digraph.wythoffPairs) :
    ∃ α' : Ordinal.{u}, α' < α ∧ (α', β) ∈ transfiniteWythoffPSet := by
  let α' := cnfPatch α β e₀ A' (fun _ b ↦ wythoffPartner b) wythoffPartner_zero
  refine ⟨α', cnfPatch_lt wythoffPartner_zero hlt, mem_transfiniteWythoffPSet_iff.mpr fun e ↦ ?_⟩
  rw [cnfCoeff_cnfPatch]
  rcases lt_trichotomy e e₀ with he_lt | rfl | he_gt
  · simp only [he_lt.not_gt, he_lt.ne, ↓reduceIte]; exact wythoffPartner_mem (Ordinal.cnfCoeff β e)
  · simp [hpair]
  · simp [he_gt, hhi e he_gt]

private lemma transfiniteWythoff_dom_diag {α β e₀ : Ordinal.{u}} {A' B' t : ℕ}
    (hhi : ∀ e > e₀, (Ordinal.cnfCoeff α e, Ordinal.cnfCoeff β e) ∈ Digraph.wythoffPairs)
    (ht : 1 ≤ t) (hA : A' + t = Ordinal.cnfCoeff α e₀) (hB : B' + t = Ordinal.cnfCoeff β e₀)
    (hpair : (A', B') ∈ Digraph.wythoffPairs) :
    ∃ q : Ordinal.{u} × Ordinal.{u}, transfiniteWythoff.Adj (α, β) q ∧
      q ∈ transfiniteWythoffPSet := by
  let α' := cnfPatch α β e₀ A' (fun a b ↦ (diagWythoffPair a b).1)
    (congrArg Prod.fst diagWythoffPair_zero_zero)
  let β' := cnfPatch β α e₀ B' (fun b a ↦ (diagWythoffPair a b).2)
    (congrArg Prod.snd diagWythoffPair_zero_zero)
  have hα'lt : α' < α := cnfPatch_lt _ (by omega)
  have hβ'lt : β' < β := cnfPatch_lt _ (by omega)
  have hsum_eq : Ordinal.nadd α β' = Ordinal.nadd β α' := by
    rw [← Ordinal.cnfCoeff_inj]; ext e
    simp only [Ordinal.cnfCoeff_nadd, Finsupp.add_apply, α', β', cnfCoeff_cnfPatch]
    rcases lt_trichotomy e e₀ with he_lt | rfl | he_gt
    · simp only [he_lt.not_gt, he_lt.ne, ↓reduceIte]
      exact diagWythoffPair_eq (Ordinal.cnfCoeff α e) (Ordinal.cnfCoeff β e)
    · simp only [lt_irrefl, ↓reduceIte]; omega
    · simp only [he_gt, ↓reduceIte, add_comm]
  refine ⟨(α', β'), transfiniteWythoff_adj_iff'.mpr (.inr (.inr ⟨hα'lt, hβ'lt, hsum_eq⟩)),
    mem_transfiniteWythoffPSet_iff.mpr fun e ↦ ?_⟩
  simp only [α', β', cnfCoeff_cnfPatch]
  rcases lt_trichotomy e e₀ with he_lt | rfl | he_gt
  · simp only [he_lt.not_gt, he_lt.ne, ↓reduceIte]
    exact diagWythoffPair_mem (Ordinal.cnfCoeff α e) (Ordinal.cnfCoeff β e)
  · simp [hpair]
  · simp [he_gt, hhi e he_gt]

private lemma transfiniteWythoff_dominating :
    ∀ p : Ordinal.{u} × Ordinal.{u}, p ∉ transfiniteWythoffPSet →
      ∃ q : Ordinal.{u} × Ordinal.{u}, transfiniteWythoff.Adj p q ∧
        q ∈ transfiniteWythoffPSet := by
  rintro ⟨α, β⟩ hnot; classical
  let s : Finset Ordinal.{u} :=
    ((Ordinal.cnfCoeff α).support ∪ (Ordinal.cnfCoeff β).support).filter
      fun e ↦ (Ordinal.cnfCoeff α e, Ordinal.cnfCoeff β e) ∉ Digraph.wythoffPairs
  have hmem_s : ∀ e, (Ordinal.cnfCoeff α e, Ordinal.cnfCoeff β e) ∉ Digraph.wythoffPairs →
      e ∈ s := fun e he ↦ by
    refine Finset.mem_filter.mpr ⟨Finset.mem_union.mpr ?_, he⟩
    by_contra hboth
    rw [not_or, Finsupp.mem_support_iff, not_ne_iff, Finsupp.mem_support_iff, not_ne_iff] at hboth
    exact he (by rw [hboth.1, hboth.2]; exact zero_zero_mem_wythoffPairs)
  have hs : s.Nonempty := by
    rw [mem_transfiniteWythoffPSet_iff] at hnot; push Not at hnot
    obtain ⟨e, he⟩ := hnot; exact ⟨e, hmem_s e he⟩
  let e₀ := s.max' hs
  have he₀_not : (Ordinal.cnfCoeff α e₀, Ordinal.cnfCoeff β e₀) ∉ Digraph.wythoffPairs :=
    (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
  have hhi : ∀ e > e₀, (Ordinal.cnfCoeff α e, Ordinal.cnfCoeff β e) ∈ Digraph.wythoffPairs :=
    fun e he ↦ by_contra fun hmem ↦ (Finset.le_max' s e (hmem_s e hmem)).not_gt he
  obtain ⟨⟨A', B'⟩, hadj₀, hpair₀⟩ := Digraph.wythoffPairs_external_domination he₀_not
  rcases Digraph.wythoff_adj_iff.mp hadj₀ with hH | hV | hD
  · obtain ⟨hA', hB'⟩ := Digraph.mem_wythoffHorizMoves_iff.mp hH
    dsimp only at hA' hB'; rw [hB'] at hpair₀
    obtain ⟨α', hα'lt, hmem'⟩ := transfiniteWythoff_dom_horiz hhi hA' hpair₀
    exact ⟨(α', β), transfiniteWythoff_adj_iff.mpr (.inl ⟨hα'lt, rfl⟩), hmem'⟩
  · obtain ⟨hA', hB'⟩ := Digraph.mem_wythoffVertMoves_iff.mp hV
    dsimp only at hA' hB'; rw [hA'] at hpair₀
    obtain ⟨β', hβ'lt, hmem'⟩ := transfiniteWythoff_dom_horiz
      (fun e he ↦ Digraph.swap_mem_wythoffPairs_iff.mpr (hhi e he)) hB'
      (Digraph.swap_mem_wythoffPairs_iff.mpr hpair₀)
    exact ⟨(α, β'), transfiniteWythoff_adj_iff.mpr (.inr (.inl ⟨rfl, hβ'lt⟩)),
      swap_mem_transfiniteWythoffPSet_iff.mp hmem'⟩
  · obtain ⟨t, ht, hA', hB'⟩ := Digraph.mem_wythoffDiagMoves_iff.mp hD
    dsimp only at hA' hB'
    exact transfiniteWythoff_dom_diag hhi ht hA' hB' hpair₀

/-- **P-positions of transfinite Wythoff Nim**: `(α, β)` is a P-position iff
`(Ordinal.cnfCoeff α e, Ordinal.cnfCoeff β e) ∈ Digraph.wythoffPairs` for all `e`. -/
theorem thm_transfiniteWythoff (p : Ordinal.{u} × Ordinal.{u}) :
    transfiniteWythoff.IsPPosition transfiniteWythoff_wellFounded_flip p ↔
      p ∈ transfiniteWythoffPSet :=
  Digraph.isPPosition_iff_of_kernel transfiniteWythoff_wellFounded_flip
    transfiniteWythoff_stable transfiniteWythoff_dominating p

end TransfiniteWythoff

/-! ### 3. Transfinite Yama Nim and Transfinite Triangular Nim -/

section TransfiniteYamaAndTriangular

/-- **Transfinite Yama Nim** on `Ordinal.{u} × Ordinal.{u}`: moves `(α, β)` to `(α', β + 1)`
with `α' + 1 < α`, or to `(α + 1, β')` with `β' + 1 < β`. -/
def transfiniteYama : Digraph (Ordinal.{u} × Ordinal.{u}) where
  Adj p q := (q.1 + 1 < p.1 ∧ q.2 = p.2 + 1) ∨ (q.1 = p.1 + 1 ∧ q.2 + 1 < p.2)

/-- Definitional unfolding of `transfiniteYama`. -/
lemma transfiniteYama_def :
    transfiniteYama.{u} =
      ⟨fun p q : Ordinal.{u} × Ordinal.{u} ↦
        (q.1 + 1 < p.1 ∧ q.2 = p.2 + 1) ∨ (q.1 = p.1 + 1 ∧ q.2 + 1 < p.2)⟩ := by rfl

/-- Adjacency characterization for `transfiniteYama`. -/
@[simp]
theorem transfiniteYama_adj_iff {p q : Ordinal.{u} × Ordinal.{u}} :
    transfiniteYama.Adj p q ↔
      (q.1 + 1 < p.1 ∧ q.2 = p.2 + 1) ∨ (q.1 = p.1 + 1 ∧ q.2 + 1 < p.2) := Iff.rfl

/-- Every move in `transfiniteYama` strictly decreases `Ordinal.nadd p.1 p.2`. -/
theorem nadd_lt_nadd_of_transfiniteYama_adj {p q : Ordinal.{u} × Ordinal.{u}}
    (h : transfiniteYama.Adj p q) : Ordinal.nadd q.1 q.2 < Ordinal.nadd p.1 p.2 := by
  rcases transfiniteYama_adj_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2, ← Ordinal.nadd_one p.2, ← Ordinal.nadd_assoc, Ordinal.nadd_right_comm,
      Ordinal.nadd_one q.1]
    exact (Ordinal.nadd_lt_nadd_iff_right p.2).mpr h1
  · rw [h1, ← Ordinal.nadd_one p.1, Ordinal.nadd_assoc, Ordinal.one_nadd q.2]
    exact (Ordinal.nadd_lt_nadd_iff_left p.1).mpr h2

/-- The reverse move relation of `transfiniteYama` is well-founded via `Ordinal.nadd`. -/
theorem transfiniteYama_wellFounded_flip : WellFounded (flip transfiniteYama.{u}.Adj) :=
  Subrelation.wf nadd_lt_nadd_of_transfiniteYama_adj
    (InvImage.wf (fun p : Ordinal.{u} × Ordinal.{u} ↦ Ordinal.nadd p.1 p.2) wellFounded_lt)

private lemma transfiniteYama_adj_swap {p q : Ordinal.{u} × Ordinal.{u}}
    (h : transfiniteYama.Adj p q) : transfiniteYama.Adj p.swap q.swap := by
  rcases transfiniteYama_adj_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact transfiniteYama_adj_iff.mpr (.inr ⟨h2, h1⟩)
  · exact transfiniteYama_adj_iff.mpr (.inl ⟨h2, h1⟩)

/-- Coordinate transposition `(α, β) ↦ (β, α)` as an automorphism of `transfiniteYama`. -/
def transfiniteYama_swapIso : transfiniteYama.{u}.Iso transfiniteYama.{u} where
  toEquiv := Equiv.prodComm Ordinal.{u} Ordinal.{u}
  map_rel_iff' := ⟨transfiniteYama_adj_swap, transfiniteYama_adj_swap⟩

/-- Evaluation of `transfiniteYama_swapIso` on `p`. -/
@[simp]
theorem transfiniteYama_swapIso_apply (p : Ordinal.{u} × Ordinal.{u}) :
    transfiniteYama_swapIso p = p.swap := by rfl

/-- Evaluation of `transfiniteYama_swapIso.symm` on `p`. -/
@[simp]
theorem transfiniteYama_swapIso_symm_apply (p : Ordinal.{u} × Ordinal.{u}) :
    transfiniteYama_swapIso.symm p = p.swap := by rfl

/-- **Transfinite Triangular Nim** on `Ordinal.{u} × Ordinal.{u}`: moves `(α, β)` to `(α', β')`
with `(α' < α ∧ β < β')` or `(α < α' ∧ β' < β)` and `Ordinal.nadd α' β' < Ordinal.nadd α β`. -/
def transfiniteTriangular : Digraph (Ordinal.{u} × Ordinal.{u}) where
  Adj p q :=
    ((q.1 < p.1 ∧ p.2 < q.2) ∨ (p.1 < q.1 ∧ q.2 < p.2)) ∧
      Ordinal.nadd q.1 q.2 < Ordinal.nadd p.1 p.2

/-- Definitional unfolding of `transfiniteTriangular`. -/
lemma transfiniteTriangular_def :
    transfiniteTriangular.{u} =
      ⟨fun p q : Ordinal.{u} × Ordinal.{u} ↦
        ((q.1 < p.1 ∧ p.2 < q.2) ∨ (p.1 < q.1 ∧ q.2 < p.2)) ∧
          Ordinal.nadd q.1 q.2 < Ordinal.nadd p.1 p.2⟩ := by rfl

/-- Adjacency characterization for `transfiniteTriangular`. -/
@[simp]
theorem transfiniteTriangular_adj_iff {p q : Ordinal.{u} × Ordinal.{u}} :
    transfiniteTriangular.Adj p q ↔
      ((q.1 < p.1 ∧ p.2 < q.2) ∨ (p.1 < q.1 ∧ q.2 < p.2)) ∧
        Ordinal.nadd q.1 q.2 < Ordinal.nadd p.1 p.2 := Iff.rfl

/-- Every move in `transfiniteTriangular` strictly decreases `Ordinal.nadd p.1 p.2`. -/
theorem nadd_lt_nadd_of_transfiniteTriangular_adj {p q : Ordinal.{u} × Ordinal.{u}}
    (h : transfiniteTriangular.Adj p q) : Ordinal.nadd q.1 q.2 < Ordinal.nadd p.1 p.2 :=
  (transfiniteTriangular_adj_iff.mp h).2

/-- The reverse move relation of `transfiniteTriangular` is well-founded via `Ordinal.nadd`. -/
theorem transfiniteTriangular_wellFounded_flip :
    WellFounded (flip transfiniteTriangular.{u}.Adj) :=
  Subrelation.wf nadd_lt_nadd_of_transfiniteTriangular_adj
    (InvImage.wf (fun p : Ordinal.{u} × Ordinal.{u} ↦ Ordinal.nadd p.1 p.2) wellFounded_lt)

private lemma transfiniteTriangular_adj_swap {p q : Ordinal.{u} × Ordinal.{u}}
    (h : transfiniteTriangular.Adj p q) : transfiniteTriangular.Adj p.swap q.swap := by
  rcases transfiniteTriangular_adj_iff.mp h with ⟨hdir, hsum⟩
  refine transfiniteTriangular_adj_iff.mpr ⟨?_, ?_⟩
  · rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inr ⟨h2, h1⟩
    · exact .inl ⟨h2, h1⟩
  · simpa only [Prod.fst_swap, Prod.snd_swap, Ordinal.nadd_comm] using hsum

/-- Coordinate transposition `(α, β) ↦ (β, α)` as an automorphism of `transfiniteTriangular`. -/
def transfiniteTriangular_swapIso :
    transfiniteTriangular.{u}.Iso transfiniteTriangular.{u} where
  toEquiv := Equiv.prodComm Ordinal.{u} Ordinal.{u}
  map_rel_iff' := ⟨transfiniteTriangular_adj_swap, transfiniteTriangular_adj_swap⟩

/-- Evaluation of `transfiniteTriangular_swapIso` on `p`. -/
@[simp]
theorem transfiniteTriangular_swapIso_apply (p : Ordinal.{u} × Ordinal.{u}) :
    transfiniteTriangular_swapIso p = p.swap := by rfl

/-- Evaluation of `transfiniteTriangular_swapIso.symm` on `p`. -/
@[simp]
theorem transfiniteTriangular_swapIso_symm_apply (p : Ordinal.{u} × Ordinal.{u}) :
    transfiniteTriangular_swapIso.symm p = p.swap := by rfl

/-- Every move in `transfiniteYama` is also a valid move in `transfiniteTriangular`. -/
theorem transfiniteYama_le_transfiniteTriangular :
    transfiniteYama.{u} ≤ transfiniteTriangular.{u} := by
  intro p q hpq
  refine transfiniteTriangular_adj_iff.mpr ⟨?_, nadd_lt_nadd_of_transfiniteYama_adj hpq⟩
  rcases transfiniteYama_adj_iff.mp hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨(Order.lt_add_one_iff.mpr le_rfl).trans h1, h2 ▸ Order.lt_add_one_iff.mpr le_rfl⟩
  · exact .inr ⟨h1 ▸ Order.lt_add_one_iff.mpr le_rfl, (Order.lt_add_one_iff.mpr le_rfl).trans h2⟩

end TransfiniteYamaAndTriangular

/-! ### 4. Erratum disproof and sharp P-position repair for Yama and Triangular Nim -/

section TransfiniteYamaTriangularErratumAndRepair

/-- Literal P-position predicate `p.1 + 1 = p.2 ∨ p.2 + 1 = p.1`, omitting `p.1 = p.2`. -/
def transfiniteYamaLitP (p : Ordinal.{u} × Ordinal.{u}) : Prop :=
  p.1 + 1 = p.2 ∨ p.2 + 1 = p.1

/-- Definitional unfolding of `transfiniteYamaLitP`. -/
lemma transfiniteYamaLitP_def :
    transfiniteYamaLitP.{u} = fun p : Ordinal.{u} × Ordinal.{u} ↦
      p.1 + 1 = p.2 ∨ p.2 + 1 = p.1 := by rfl

/-- Characterization of `transfiniteYamaLitP`. -/
@[simp]
theorem transfiniteYamaLitP_iff {p : Ordinal.{u} × Ordinal.{u}} :
    transfiniteYamaLitP p ↔ p.1 + 1 = p.2 ∨ p.2 + 1 = p.1 := Iff.rfl

/-- Repaired P-position predicate `p.1 = p.2 ∨ p.1 + 1 = p.2 ∨ p.2 + 1 = p.1`. -/
def transfiniteDiffLeOne (p : Ordinal.{u} × Ordinal.{u}) : Prop :=
  p.1 = p.2 ∨ p.1 + 1 = p.2 ∨ p.2 + 1 = p.1

/-- Definitional unfolding of `transfiniteDiffLeOne`. -/
lemma transfiniteDiffLeOne_def :
    transfiniteDiffLeOne.{u} = fun p : Ordinal.{u} × Ordinal.{u} ↦
      p.1 = p.2 ∨ p.1 + 1 = p.2 ∨ p.2 + 1 = p.1 := by rfl

/-- Characterization of `transfiniteDiffLeOne`. -/
@[simp]
theorem transfiniteDiffLeOne_iff {p : Ordinal.{u} × Ordinal.{u}} :
    transfiniteDiffLeOne p ↔ p.1 = p.2 ∨ p.1 + 1 = p.2 ∨ p.2 + 1 = p.1 := Iff.rfl

/-- Swapping coordinates preserves `transfiniteDiffLeOne`. -/
theorem swap_transfiniteDiffLeOne_iff {p : Ordinal.{u} × Ordinal.{u}} :
    transfiniteDiffLeOne p.swap ↔ transfiniteDiffLeOne p := by
  simp only [transfiniteDiffLeOne_iff, Prod.fst_swap, Prod.snd_swap, eq_comm]; tauto

private lemma transfiniteTriangular_stable_left {α β α' β' : Ordinal.{u}}
    (hα : α' < α) (hβ : β < β') (hsum : Ordinal.nadd α' β' < Ordinal.nadd α β)
    (hp : transfiniteDiffLeOne (α, β)) (hq : transfiniteDiffLeOne (α', β')) : False := by
  rw [transfiniteDiffLeOne_iff] at hp hq; dsimp only at hp hq
  have absurd_succ : α' + 1 < β' → False := fun hlt ↦ by
    have hlt_ab : α' < β' := (Order.lt_add_one_iff.mpr le_rfl).trans hlt
    rcases hq with heq | heq | heq
    · exact hlt_ab.ne heq
    · exact hlt.ne heq
    · exact (hlt_ab.trans (Order.lt_add_one_iff.mpr le_rfl)).ne' heq
  rcases hp with rfl | hsucc | hsucc
  · exact absurd_succ ((Order.add_one_le_of_lt hα).trans_lt hβ)
  · exact absurd_succ
      (((Order.add_one_le_of_lt hα).trans_lt (hsucc ▸ Order.lt_add_one_iff.mpr le_rfl)).trans hβ)
  · have hα'_le : α' ≤ β := Order.lt_add_one_iff.mp (hsucc.symm ▸ hα)
    rcases hq with heq | heq | heq
    · exact (hα'_le.trans_lt hβ).ne heq
    · rcases hα'_le.eq_or_lt with rfl | hα'_lt
      · rw [show β' = α from by rw [← heq, hsucc], Ordinal.nadd_comm α' α] at hsum
        exact lt_irrefl _ hsum
      · exact ((Order.add_one_le_of_lt hα'_lt).trans_lt hβ).ne heq
    · exact ((hα'_le.trans_lt hβ).trans (Order.lt_add_one_iff.mpr le_rfl)).ne' heq

private lemma transfiniteTriangular_stable :
    ∀ ⦃p q : Ordinal.{u} × Ordinal.{u}⦄, transfiniteDiffLeOne p →
      transfiniteTriangular.Adj p q → ¬ transfiniteDiffLeOne q := by
  rintro ⟨α, β⟩ ⟨α', β'⟩ hp hadj hq
  rcases transfiniteTriangular_adj_iff.mp hadj with ⟨⟨hα, hβ⟩ | ⟨hα, hβ⟩, hsum⟩
  · exact transfiniteTriangular_stable_left hα hβ hsum hp hq
  · rw [Ordinal.nadd_comm α' β', Ordinal.nadd_comm α β] at hsum
    exact transfiniteTriangular_stable_left hβ hα hsum
      (swap_transfiniteDiffLeOne_iff.mpr hp) (swap_transfiniteDiffLeOne_iff.mpr hq)

private lemma transfiniteYama_dominating :
    ∀ p : Ordinal.{u} × Ordinal.{u}, ¬ transfiniteDiffLeOne p →
      ∃ q : Ordinal.{u} × Ordinal.{u}, transfiniteYama.Adj p q ∧ transfiniteDiffLeOne q := by
  rintro ⟨α, β⟩ hnot
  rw [transfiniteDiffLeOne_iff] at hnot; push Not at hnot
  rcases hnot with ⟨hne, h1, h2⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨(α + 1, α), transfiniteYama_adj_iff.mpr
        (.inr ⟨rfl, lt_of_le_of_ne (Order.add_one_le_of_lt hlt) h1⟩),
      transfiniteDiffLeOne_iff.mpr (.inr (.inr rfl))⟩
  · exact ⟨(β, β + 1), transfiniteYama_adj_iff.mpr
        (.inl ⟨lt_of_le_of_ne (Order.add_one_le_of_lt hgt) h2, rfl⟩),
      transfiniteDiffLeOne_iff.mpr (.inr (.inl rfl))⟩

/-- **Repaired P-positions of transfinite Yama Nim**: `(α, β)` is a P-position iff
`α = β ∨ α + 1 = β ∨ β + 1 = α`. -/
theorem thm_transfiniteYama_repaired (p : Ordinal.{u} × Ordinal.{u}) :
    transfiniteYama.IsPPosition transfiniteYama_wellFounded_flip p ↔ transfiniteDiffLeOne p :=
  Digraph.isPPosition_iff_of_kernel transfiniteYama_wellFounded_flip
    (fun _ _ hp hadj ↦
      transfiniteTriangular_stable hp (transfiniteYama_le_transfiniteTriangular hadj))
    transfiniteYama_dominating p

/-- **Repaired P-positions of transfinite Triangular Nim**: `(α, β)` is a P-position iff
`α = β ∨ α + 1 = β ∨ β + 1 = α`. -/
theorem thm_transfiniteTriangular_repaired (p : Ordinal.{u} × Ordinal.{u}) :
    transfiniteTriangular.IsPPosition transfiniteTriangular_wellFounded_flip p ↔
      transfiniteDiffLeOne p :=
  Digraph.isPPosition_iff_of_kernel transfiniteTriangular_wellFounded_flip
    transfiniteTriangular_stable
    (fun p hp ↦
      let ⟨q, hadj, hq⟩ := transfiniteYama_dominating p hp
      ⟨q, transfiniteYama_le_transfiniteTriangular hadj, hq⟩) p

/-- `(0, 0)` is a terminal sink of `transfiniteYama`. -/
theorem isSink_transfiniteYama_zero_zero : transfiniteYama.{u}.IsSink (0, 0) :=
  Digraph.isSink_iff.mpr fun _ hq ↦ by
    rcases transfiniteYama_adj_iff.mp hq with ⟨h1, _⟩ | ⟨_, h2⟩ <;> exact not_lt_of_ge zero_le ‹_›

/-- `(0, 0)` is a terminal sink of `transfiniteTriangular`. -/
theorem isSink_transfiniteTriangular_zero_zero : transfiniteTriangular.{u}.IsSink (0, 0) :=
  Digraph.isSink_iff.mpr fun _ hq ↦ by
    rcases (transfiniteTriangular_adj_iff.mp hq).1 with ⟨h1, _⟩ | ⟨_, h2⟩ <;>
      exact not_lt_of_ge zero_le ‹_›

/-- `(0, 0)` is a P-position of `transfiniteYama`. -/
theorem isPPosition_transfiniteYama_zero_zero :
    transfiniteYama.{u}.IsPPosition transfiniteYama_wellFounded_flip (0, 0) :=
  Digraph.isPPosition_of_isSink isSink_transfiniteYama_zero_zero

/-- `(0, 0)` is a P-position of `transfiniteTriangular`. -/
theorem isPPosition_transfiniteTriangular_zero_zero :
    transfiniteTriangular.{u}.IsPPosition transfiniteTriangular_wellFounded_flip (0, 0) :=
  Digraph.isPPosition_of_isSink isSink_transfiniteTriangular_zero_zero

/-- `(0, 0)` does not satisfy `transfiniteYamaLitP`. -/
theorem not_transfiniteYamaLitP_zero_zero : ¬ transfiniteYamaLitP (0, 0) := by
  rw [transfiniteYamaLitP_iff]; rintro (h | h) <;> simp at h

/-- `(ω, ω)` is not a sink of `transfiniteYama`: it moves to `(0, ω + 1)`. -/
theorem not_isSink_transfiniteYama_omega0_omega0 :
    ¬ transfiniteYama.{u}.IsSink (Ordinal.omega0, Ordinal.omega0) := fun hsk ↦
  hsk (0, Ordinal.omega0 + 1)
    (transfiniteYama_adj_iff.mpr (.inl ⟨by simp [Ordinal.one_lt_omega0], rfl⟩))

/-- `(ω, ω)` is not a sink of `transfiniteTriangular`: it moves to `(0, ω + 1)`. -/
theorem not_isSink_transfiniteTriangular_omega0_omega0 :
    ¬ transfiniteTriangular.{u}.IsSink (Ordinal.omega0, Ordinal.omega0) := fun hsk ↦
  not_isSink_transfiniteYama_omega0_omega0
    (Digraph.IsSink.anti transfiniteYama_le_transfiniteTriangular hsk)

/-- No legal move from `(ω, ω)` in `transfiniteTriangular` reaches `transfiniteDiffLeOne`. -/
theorem not_transfiniteDiffLeOne_of_transfiniteTriangular_adj_omega0_omega0
    {q : Ordinal.{u} × Ordinal.{u}}
    (hq : transfiniteTriangular.Adj (Ordinal.omega0, Ordinal.omega0) q) :
    ¬ transfiniteDiffLeOne q :=
  transfiniteTriangular_stable (transfiniteDiffLeOne_iff.mpr (.inl rfl)) hq

/-- No legal move from `(ω, ω)` in `transfiniteYama` reaches `transfiniteDiffLeOne`. -/
theorem not_transfiniteDiffLeOne_of_transfiniteYama_adj_omega0_omega0
    {q : Ordinal.{u} × Ordinal.{u}}
    (hq : transfiniteYama.Adj (Ordinal.omega0, Ordinal.omega0) q) : ¬ transfiniteDiffLeOne q :=
  not_transfiniteDiffLeOne_of_transfiniteTriangular_adj_omega0_omega0
    (transfiniteYama_le_transfiniteTriangular hq)

/-- `(ω, ω)` is a P-position of `transfiniteYama`. -/
theorem isPPosition_transfiniteYama_omega0_omega0 :
    transfiniteYama.{u}.IsPPosition transfiniteYama_wellFounded_flip
      (Ordinal.omega0, Ordinal.omega0) :=
  (thm_transfiniteYama_repaired (Ordinal.omega0, Ordinal.omega0)).mpr
    (transfiniteDiffLeOne_iff.mpr (.inl rfl))

/-- `(ω, ω)` is a P-position of `transfiniteTriangular`. -/
theorem isPPosition_transfiniteTriangular_omega0_omega0 :
    transfiniteTriangular.{u}.IsPPosition transfiniteTriangular_wellFounded_flip
      (Ordinal.omega0, Ordinal.omega0) :=
  (thm_transfiniteTriangular_repaired (Ordinal.omega0, Ordinal.omega0)).mpr
    (transfiniteDiffLeOne_iff.mpr (.inl rfl))

/-- `(ω, ω)` does not satisfy `transfiniteYamaLitP`. -/
theorem not_transfiniteYamaLitP_omega0_omega0 :
    ¬ transfiniteYamaLitP (Ordinal.omega0, Ordinal.omega0) := by
  rw [transfiniteYamaLitP_iff]
  rintro (h | h) <;> exact (Order.lt_add_one_iff.mpr le_rfl).ne' h

/-- Disproof of the literal theorem statement for `transfiniteYama`. -/
theorem not_thm_transfiniteYama_literal :
    ¬ (∀ p : Ordinal.{u} × Ordinal.{u},
      transfiniteYama.IsPPosition transfiniteYama_wellFounded_flip p ↔
        transfiniteYamaLitP p) := fun h ↦
  not_transfiniteYamaLitP_omega0_omega0
    ((h (Ordinal.omega0, Ordinal.omega0)).mp isPPosition_transfiniteYama_omega0_omega0)

/-- Disproof of the literal theorem statement for `transfiniteTriangular`. -/
theorem not_thm_transfiniteTriangular_literal :
    ¬ (∀ p : Ordinal.{u} × Ordinal.{u},
      transfiniteTriangular.IsPPosition transfiniteTriangular_wellFounded_flip p ↔
        transfiniteYamaLitP p) := fun h ↦
  not_transfiniteYamaLitP_omega0_omega0
    ((h (Ordinal.omega0, Ordinal.omega0)).mp isPPosition_transfiniteTriangular_omega0_omega0)

/-- Dual-witness disproof of the literal P-position claim for `transfiniteYama` at `(0, 0)` and
`(ω, ω)`. -/
theorem exists_counterexamples_transfiniteYama_literal :
    (transfiniteYama.{u}.IsSink (0, 0) ∧
      transfiniteYama.{u}.IsPPosition transfiniteYama_wellFounded_flip (0, 0) ∧
      ¬ transfiniteYamaLitP (0, 0)) ∧
    (¬ transfiniteYama.{u}.IsSink (Ordinal.omega0, Ordinal.omega0) ∧
      transfiniteYama.{u}.IsPPosition transfiniteYama_wellFounded_flip
        (Ordinal.omega0, Ordinal.omega0) ∧
      ¬ transfiniteYamaLitP (Ordinal.omega0, Ordinal.omega0)) :=
  ⟨⟨isSink_transfiniteYama_zero_zero, isPPosition_transfiniteYama_zero_zero,
      not_transfiniteYamaLitP_zero_zero⟩,
    ⟨not_isSink_transfiniteYama_omega0_omega0, isPPosition_transfiniteYama_omega0_omega0,
      not_transfiniteYamaLitP_omega0_omega0⟩⟩

/-- Dual-witness disproof of the literal P-position claim for `transfiniteTriangular` at `(0, 0)`
and `(ω, ω)`. -/
theorem exists_counterexamples_transfiniteTriangular_literal :
    (transfiniteTriangular.{u}.IsSink (0, 0) ∧
      transfiniteTriangular.{u}.IsPPosition transfiniteTriangular_wellFounded_flip (0, 0) ∧
      ¬ transfiniteYamaLitP (0, 0)) ∧
    (¬ transfiniteTriangular.{u}.IsSink (Ordinal.omega0, Ordinal.omega0) ∧
      transfiniteTriangular.{u}.IsPPosition transfiniteTriangular_wellFounded_flip
        (Ordinal.omega0, Ordinal.omega0) ∧
      ¬ transfiniteYamaLitP (Ordinal.omega0, Ordinal.omega0)) :=
  ⟨⟨isSink_transfiniteTriangular_zero_zero, isPPosition_transfiniteTriangular_zero_zero,
      not_transfiniteYamaLitP_zero_zero⟩,
    ⟨not_isSink_transfiniteTriangular_omega0_omega0,
      isPPosition_transfiniteTriangular_omega0_omega0,
      not_transfiniteYamaLitP_omega0_omega0⟩⟩

end TransfiniteYamaTriangularErratumAndRepair

end Papers.arxiv_2310_06610
