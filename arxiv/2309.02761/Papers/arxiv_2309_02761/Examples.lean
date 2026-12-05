module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreea-Teodora Nász, "Solving the Weighted
   HOM-Problem With the Help of Unambiguity", arXiv:2309.02761,
   https://arxiv.org/abs/2309.02761, DOI: https://doi.org/10.4204/EPTCS.386.16. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02761.Regularity
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Paper Examples and Joint-Hypothesis Non-Vacuity Witnesses

This module formalizes all concrete examples and Section 5 counterexamples from Nász
(`arXiv:2309.02761`) and provides unconditional non-degenerate joint-hypothesis witnesses for the
main theorems:

1. **Example `ex:tetris` (`main.tex:924-931`)**: a non-injective yet tetris-free tree homomorphism
   `hTetris`, contrasted with the non-tetris-free homomorphism `hHatTetris`.
2. **Example `ex:hom image` (`main.tex:447-479`)**: the running `WTA` `A_hom` over `ℕ` and tree
   homomorphism `hHom`, jointly witnessing `lm:WTAh for hom image`, `prop:tetris and unamb`,
   `thm:regularity`, `cor:reg decid`, and `cor:hom decid` on a non-regular instance
   (`¬ IsRegularSeries (TreeHom.homImage hHom A_hom.series)`), paired with a regular variant
   `A_homReg` (`IsRegularSeries (TreeHom.homImage hHom A_homReg.series)`).
3. **Section 5 counterexamples (`main.tex:981-1037`)**:
   * `A_notHUnamb` over the arctic semiring `ArcticNat` (unambiguous, tetris-free `hTetris`, not
     `hTetris`-unambiguous, with ambiguous `homImageWTAh`), and
   * `A_hat` over `ℕ` (1-state deterministic, non-tetris-free `hHatTetris`, with ambiguous
     `homImageWTAh`).

## Main definitions

* `Papers.arxiv_2309_02761.ArcticNat`
* `Papers.arxiv_2309_02761.hTetris`
* `Papers.arxiv_2309_02761.hHatTetris`
* `Papers.arxiv_2309_02761.hHom`
* `Papers.arxiv_2309_02761.A_hom`
* `Papers.arxiv_2309_02761.A_homReg`

## Main results

* `Papers.arxiv_2309_02761.isTetrisFree_hTetris`
* `Papers.arxiv_2309_02761.not_injective_hTetris`
* `Papers.arxiv_2309_02761.not_isTetrisFree_hHatTetris`
* `Papers.arxiv_2309_02761.not_isRegularSeries_homImage_A_hom`
* `Papers.arxiv_2309_02761.isRegularSeries_homImage_A_homReg`
* `Papers.arxiv_2309_02761.not_isUnambiguous_homImage_A_notHUnamb`
* `Papers.arxiv_2309_02761.not_isUnambiguous_homImage_A_hat`

## References

* A.-T. Nász, *Solving the Weighted HOM-Problem With the Help of Unambiguity*, EPTCS 386 (2023),
  Examples `ex:hom image`, `ex:tetris`, and Section 5 counterexamples, `arXiv:2309.02761`.
-/

namespace Papers.arxiv_2309_02761

public section

/-! ### Helper Constructors and Small-Arity Rule Lemmas -/

private abbrev leaf {Γ : Type*} {rk : Γ → ℕ} {Z : Type*} (σ : Γ) (h : rk σ = 0) :
    RankedTree rk Z :=
  RankedTree.node σ fun i ↦ Fin.elim0 (h ▸ i)

private abbrev unary {Γ : Type*} {rk : Γ → ℕ} {Z : Type*} (σ : Γ) (t : RankedTree rk Z) :
    RankedTree rk Z :=
  RankedTree.node σ fun _ ↦ t

private abbrev binary {Γ : Type*} {rk : Γ → ℕ} {Z : Type*} (σ : Γ)
    (t₁ t₂ : RankedTree rk Z) : RankedTree rk Z :=
  RankedTree.node σ fun i ↦ if i.val = 0 then t₁ else t₂

private theorem mkWTA_lhs_eq {Γ : Type*} {rk : Γ → ℕ} {Q : Type*}
    (σ : Γ) (ch : Fin (rk σ) → Q) (q : Q) :
    (Rule.mkWTA σ ch q).lhs = RankedTree.node σ fun i ↦ RankedTree.var (ch i) := rfl

private theorem posVar_mkWTA_zero {Γ : Type*} {rk : Γ → ℕ} {Q : Type*}
    {σ : Γ} (h : rk σ = 0) (f : Fin (rk σ) → Q) (q : Q) :
    (Rule.mkWTA σ f q).lhs.posVar = ∅ := by
  ext p
  simp only [Rule.mkWTA_lhs, RankedTree.posVar_node, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_exists]
  intro i; exact Fin.elim0 (h ▸ i)

private theorem posVar_mkWTA_one {Γ : Type*} {rk : Γ → ℕ} {Q : Type*}
    {σ : Γ} (h : rk σ = 1) (q₀ q : Q) :
    (Rule.mkWTA (rk := rk) σ (fun _ ↦ q₀) q).lhs.posVar = {[0]} := by
  ext p
  simp only [Rule.mkWTA_lhs, RankedTree.posVar_node, RankedTree.posVar_var,
    Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_singleton]
  constructor
  · rintro ⟨i, _, rfl, rfl⟩
    have hi : i.val = 0 := by have := i.isLt; omega
    simp [hi]
  · rintro rfl
    exact ⟨⟨0, by omega⟩, [], rfl, rfl⟩

private theorem isValidRun_mk_zero {Γ : Type*} {rk : Γ → ℕ} {Q : Type*}
    {R : Finset (Rule rk Q)} {r : Rule rk Q}
    (hr : r ∈ R) (hpos : r.lhs.posVar = ∅)
    (sub : (p : Pos) → p ∈ r.lhs.posVar → PreRun rk Q) :
    PreRun.IsValidRun R (PreRun.mk r sub) := by
  rw [PreRun.isValidRun_mk]
  exact ⟨hr, fun _ hp ↦ False.elim (Finset.notMem_empty _ (hpos ▸ hp)),
    fun _ hp ↦ False.elim (Finset.notMem_empty _ (hpos ▸ hp)),
    fun _ hp ↦ False.elim (Finset.notMem_empty _ (hpos ▸ hp))⟩

private theorem fin_eq_zero_of_eq_one {n : ℕ} (h : n = 1) (i : Fin n) :
    i = ⟨0, by omega⟩ :=
  Fin.ext (by have := i.isLt; omega)

private theorem yield_mk_zero {Γ : Type*} {rk : Γ → ℕ} {Q : Type*}
    (r : Rule rk Q) (σ : Γ) (h : rk σ = 0)
    (hlhs : r.lhs = RankedTree.node σ fun i ↦ RankedTree.var (Fin.elim0 (h ▸ i)))
    (sub : (p : Pos) → p ∈ r.lhs.posVar → PreRun rk Q) :
    (PreRun.mk r sub).yield = leaf σ h := by
  rw [yield_mk_of_lhs_wta hlhs]
  congr 1; funext i; exact Fin.elim0 (h ▸ i)

private theorem yield_mk_unary {Γ : Type*} {rk : Γ → ℕ} {Q : Type*}
    (r : Rule rk Q) (σ : Γ) (q₀ : Q) (h : rk σ = 1)
    (hlhs : r.lhs = RankedTree.node σ fun _ ↦ RankedTree.var q₀)
    (sub : (p : Pos) → p ∈ r.lhs.posVar → PreRun rk Q) (hp0 : [0] ∈ r.lhs.posVar) :
    (PreRun.mk r sub).yield = unary σ (sub [0] hp0).yield := by
  rw [yield_mk_of_lhs_wta hlhs]
  congr 1; funext i
  have hfn : ∀ (p q : Pos) (hp : p ∈ r.lhs.posVar) (hq : q ∈ r.lhs.posVar),
      p = q → sub p hp = sub q hq := by
    rintro p _ hp hq rfl; rfl
  exact congrArg PreRun.yield (hfn [i.val] [0] _ hp0 (by congr 1; have := i.isLt; omega))

/-! ### 1. Example `ex:tetris` (`main.tex:924-931`) -/

/-- Source ranked alphabet `Σ = {a^(0), b^(0), g^(1)}` of Example `ex:tetris` and Section 5. -/
inductive SigmaTetris : Type
  | a | b | g
  deriving DecidableEq

instance : Fintype SigmaTetris :=
  Fintype.ofEquiv (Fin 3)
    { toFun := fun i ↦ match i.val with | 0 => .a | 1 => .b | _ => .g
      invFun := fun | .a => 0 | .b => 1 | .g => 2
      left_inv := fun ⟨n, hn⟩ ↦ by rcases n with _ | _ | _ | n <;> first | rfl | omega
      right_inv := fun x ↦ by cases x <;> rfl }

/-- Rank function for `SigmaTetris`. -/
@[expose]
def rkSigmaTetris : SigmaTetris → ℕ
  | .a => 0
  | .b => 0
  | .g => 1

/-- Target ranked alphabet `Δ = {c^(0), k^(2)}` of Example `ex:tetris` and Section 5. -/
inductive DeltaTetris : Type
  | c | k
  deriving DecidableEq

instance : Fintype DeltaTetris :=
  Fintype.ofEquiv Bool
    { toFun := fun b ↦ if b then .k else .c
      invFun := fun | .c => false | .k => true
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }

/-- Rank function for `DeltaTetris`. -/
@[expose]
def rkDeltaTetris : DeltaTetris → ℕ
  | .c => 0
  | .k => 2

/-- Tree homomorphism `h : T_Σ → T_Δ` of Example `ex:tetris` (`main.tex:925-927`):
`h(a) = c`, `h(b) = c`, `h(g) = k(x₁, x₁)`. -/
def hTetris : TreeHom rkSigmaTetris rkDeltaTetris where
  mapSym
    | .a => leaf .c rfl
    | .b => leaf .c rfl
    | .g => binary .k (.var ⟨0, by decide⟩) (.var ⟨0, by decide⟩)

theorem isNonerasing_hTetris : hTetris.IsNonerasing := by
  rw [TreeHom.isNonerasing_iff]
  intro σ; cases σ <;> rfl

theorem isNondeleting_hTetris : hTetris.IsNondeleting := by
  rw [TreeHom.isNondeleting_iff]
  intro σ i
  cases σ with
  | a => exact Fin.elim0 i
  | b => exact Fin.elim0 i
  | g =>
    have hi : i = ⟨0, by decide⟩ := fin_eq_zero_of_eq_one rfl i
    subst hi
    exact Finset.mem_biUnion.mpr ⟨⟨0, by decide⟩, Finset.mem_univ _, Finset.mem_singleton_self _⟩

private theorem hTetris_eval_a :
    hTetris.eval (leaf (rk := rkSigmaTetris) .a rfl) = leaf .c rfl := by
  rw [TreeHom.eval_node]
  change (leaf (rk := rkDeltaTetris) .c rfl).subst _ = leaf .c rfl
  rw [RankedTree.subst_node]
  congr 1; funext i; exact Fin.elim0 i

private theorem hTetris_eval_b :
    hTetris.eval (leaf (rk := rkSigmaTetris) .b rfl) = leaf .c rfl := by
  rw [TreeHom.eval_node]
  change (leaf (rk := rkDeltaTetris) .c rfl).subst _ = leaf .c rfl
  rw [RankedTree.subst_node]
  congr 1; funext i; exact Fin.elim0 i

theorem not_injective_hTetris : ¬ Function.Injective hTetris.eval := by
  intro hinj
  have h1 : hTetris.eval (leaf (rk := rkSigmaTetris) .a rfl) =
      hTetris.eval (leaf (rk := rkSigmaTetris) .b rfl) :=
    hTetris_eval_a.trans hTetris_eval_b.symm
  have hab := hinj h1
  cases hab

theorem isTetrisFree_hTetris : hTetris.IsTetrisFree := by
  rw [TreeHom.isTetrisFree_iff]
  have haux : ∀ s₁ s₂ : GroundTree rkSigmaTetris, hTetris.eval s₁ = hTetris.eval s₂ →
      s₁.pos = s₂.pos ∧ ∀ p ∈ s₁.pos,
        (s₁.symAt p).map hTetris.mapSymNat = (s₂.symAt p).map hTetris.mapSymNat := by
    intro s₁
    induction s₁ with
    | var e => exact Empty.elim e
    | node σ₁ ch₁ ih =>
      intro s₂ hev
      cases s₂ with
      | var e => exact Empty.elim e
      | node σ₂ ch₂ =>
        cases σ₁ <;> cases σ₂
        · refine ⟨?_, fun p hp ↦ ?_⟩
          · ext p; cases p with
            | nil => simp
            | cons a _ => simp [rkSigmaTetris]
          · cases p with
            | nil => rfl
            | cons a _ => simp [rkSigmaTetris] at hp
        · refine ⟨?_, fun p hp ↦ ?_⟩
          · ext p; cases p with
            | nil => simp
            | cons a _ => simp [rkSigmaTetris]
          · cases p with
            | nil => rfl
            | cons a _ => simp [rkSigmaTetris] at hp
        · simp [TreeHom.eval_node, hTetris] at hev
        · refine ⟨?_, fun p hp ↦ ?_⟩
          · ext p; cases p with
            | nil => simp
            | cons a _ => simp [rkSigmaTetris]
          · cases p with
            | nil => rfl
            | cons a _ => simp [rkSigmaTetris] at hp
        · refine ⟨?_, fun p hp ↦ ?_⟩
          · ext p; cases p with
            | nil => simp
            | cons a _ => simp [rkSigmaTetris]
          · cases p with
            | nil => rfl
            | cons a _ => simp [rkSigmaTetris] at hp
        · simp [TreeHom.eval_node, hTetris] at hev
        · simp [TreeHom.eval_node, hTetris] at hev
        · simp [TreeHom.eval_node, hTetris] at hev
        · have hsub : hTetris.eval (ch₁ ⟨0, by decide⟩) = hTetris.eval (ch₂ ⟨0, by decide⟩) := by
            rw [TreeHom.eval_node, TreeHom.eval_node] at hev
            dsimp only [hTetris, binary] at hev
            rw [RankedTree.subst_node, RankedTree.subst_node] at hev
            have h0 := congrArg (fun t : GroundTree rkDeltaTetris ↦ t.subtree [0]) hev
            rw [RankedTree.subtree_node_cons, RankedTree.subtree_node_cons] at h0
            simp only [rkDeltaTetris, Nat.zero_lt_two, ↓reduceDIte, ↓reduceIte,
              RankedTree.subst_var, RankedTree.subtree_nil, Option.some.injEq] at h0
            exact h0
          obtain ⟨hpos, hsym⟩ := ih ⟨0, by decide⟩ (ch₂ ⟨0, by decide⟩) hsub
          refine ⟨?_, fun p hp ↦ ?_⟩
          · ext p
            cases p with
            | nil => simp
            | cons a q =>
              simp only [RankedTree.cons_mem_pos_node_iff, rkSigmaTetris]
              constructor
              · rintro ⟨ha, hq⟩
                have ha0 : a = 0 := by omega
                subst ha0; exact ⟨ha, hpos ▸ hq⟩
              · rintro ⟨ha, hq⟩
                have ha0 : a = 0 := by omega
                subst ha0; exact ⟨ha, hpos.symm ▸ hq⟩
          · cases p with
            | nil => rfl
            | cons a q =>
              obtain ⟨ha, hq⟩ := (RankedTree.cons_mem_pos_node_iff _ ch₁ a q).mp hp
              have ha0 : a = 0 := by simp [rkSigmaTetris] at ha; omega
              subst ha0
              simpa [RankedTree.symAt_node_cons, rkSigmaTetris] using hsym q hq
  exact haux

/-- Tree homomorphism `ĥ : T_Σ → T_Δ` of Example `ex:tetris` (`main.tex:928-930`):
`ĥ(a) = c`, `ĥ(b) = k(c, c)`, `ĥ(g) = k(x₁, c)`. -/
def hHatTetris : TreeHom rkSigmaTetris rkDeltaTetris where
  mapSym
    | .a => leaf .c rfl
    | .b => binary .k (leaf .c rfl) (leaf .c rfl)
    | .g => binary .k (.var ⟨0, by decide⟩) (leaf .c rfl)

theorem isNonerasing_hHatTetris : hHatTetris.IsNonerasing := by
  rw [TreeHom.isNonerasing_iff]
  intro σ; cases σ <;> rfl

theorem isNondeleting_hHatTetris : hHatTetris.IsNondeleting := by
  rw [TreeHom.isNondeleting_iff]
  intro σ i
  cases σ with
  | a => exact Fin.elim0 i
  | b => exact Fin.elim0 i
  | g =>
    have hi : i = ⟨0, by decide⟩ := fin_eq_zero_of_eq_one rfl i
    subst hi
    exact Finset.mem_biUnion.mpr ⟨⟨0, by decide⟩, Finset.mem_univ _, Finset.mem_singleton_self _⟩

private theorem hHatTetris_eval_a :
    hHatTetris.eval (leaf (rk := rkSigmaTetris) .a rfl) = leaf .c rfl := by
  rw [TreeHom.eval_node]
  change (leaf (rk := rkDeltaTetris) .c rfl).subst _ = leaf .c rfl
  rw [RankedTree.subst_node]
  congr 1; funext i; exact Fin.elim0 i

private theorem hHatTetris_eval_b :
    hHatTetris.eval (leaf (rk := rkSigmaTetris) .b rfl) =
      binary .k (leaf .c rfl) (leaf .c rfl) := by
  rw [TreeHom.eval_node]
  change (binary (rk := rkDeltaTetris) .k (leaf .c rfl) (leaf .c rfl)).subst _ = _
  rw [RankedTree.subst_node]
  congr 1; funext ⟨n, hn⟩
  rcases n with _ | _ | n
  · simp only [↓reduceIte, RankedTree.subst_node]
    congr 1; funext i; exact Fin.elim0 i
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, RankedTree.subst_node]
    congr 1; funext i; exact Fin.elim0 i
  · simp only [rkDeltaTetris] at hn; omega

private theorem hHatTetris_eval_g (t : GroundTree rkSigmaTetris) :
    hHatTetris.eval (unary .g t) = binary .k (hHatTetris.eval t) (leaf .c rfl) := by
  rw [TreeHom.eval_node]
  change (RankedTree.node (rk := rkDeltaTetris) .k
    (fun i ↦ if i.val = 0 then .var (⟨0, by decide⟩ : Fin (rkSigmaTetris .g))
      else leaf .c rfl)).subst _ = _
  rw [RankedTree.subst_node]
  congr 1; funext ⟨n, hn⟩
  rcases n with _ | _ | n
  · simp only [↓reduceIte, RankedTree.subst_var]
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, RankedTree.subst_node]
    congr 1; funext i; exact Fin.elim0 i
  · simp only [rkDeltaTetris] at hn; omega

theorem not_isTetrisFree_hHatTetris : ¬ hHatTetris.IsTetrisFree := by
  rw [TreeHom.isTetrisFree_iff]
  intro htf
  let s₁ : GroundTree rkSigmaTetris := unary .g (leaf .a rfl)
  let s₂ : GroundTree rkSigmaTetris := leaf .b rfl
  have hev : hHatTetris.eval s₁ = hHatTetris.eval s₂ := by
    dsimp only [s₁, s₂]
    rw [hHatTetris_eval_g, hHatTetris_eval_a, hHatTetris_eval_b]
  have hpos := (htf s₁ s₂ hev).1
  have hmem : [0] ∈ s₁.pos :=
    (RankedTree.cons_mem_pos_node_iff _ _ 0 []).mpr ⟨by decide, RankedTree.nil_mem_pos _⟩
  rw [hpos] at hmem
  have hlt := ((RankedTree.cons_mem_pos_node_iff _ _ 0 []).mp hmem).1
  simp [rkSigmaTetris] at hlt

/-! ### 2. Example `ex:hom image` (`main.tex:447-479`): Joint-Hypothesis Witnesses -/

/-- Source ranked alphabet `Σ = {a^(0), g^(1), f^(1)}` of Example `ex:hom image`. -/
inductive SigmaHom : Type
  | a | g | f
  deriving DecidableEq

instance : Fintype SigmaHom :=
  Fintype.ofEquiv (Fin 3)
    { toFun := fun i ↦ match i.val with | 0 => .a | 1 => .g | _ => .f
      invFun := fun | .a => 0 | .g => 1 | .f => 2
      left_inv := fun ⟨n, hn⟩ ↦ by rcases n with _ | _ | _ | n <;> first | rfl | omega
      right_inv := fun x ↦ by cases x <;> rfl }

/-- Rank function for `SigmaHom`. -/
@[expose]
def rkSigmaHom : SigmaHom → ℕ
  | .a => 0
  | .g => 1
  | .f => 1

/-- Target ranked alphabet `Δ = {a^(0), g^(1), k^(2)}` of Example `ex:hom image`. -/
inductive DeltaHom : Type
  | a | g | k
  deriving DecidableEq

instance : Fintype DeltaHom :=
  Fintype.ofEquiv (Fin 3)
    { toFun := fun i ↦ match i.val with | 0 => .a | 1 => .g | _ => .k
      invFun := fun | .a => 0 | .g => 1 | .k => 2
      left_inv := fun ⟨n, hn⟩ ↦ by rcases n with _ | _ | _ | n <;> first | rfl | omega
      right_inv := fun x ↦ by cases x <;> rfl }

/-- Rank function for `DeltaHom`. -/
@[expose]
def rkDeltaHom : DeltaHom → ℕ
  | .a => 0
  | .g => 1
  | .k => 2

/-- Tree homomorphism `h : T_Σ → T_Δ` of Example `ex:hom image` (`main.tex:458-460`):
`h(a) = a`, `h(g) = g(x₁)`, `h(f) = k(x₁, g(x₁))`. -/
def hHom : TreeHom rkSigmaHom rkDeltaHom where
  mapSym
    | .a => leaf .a rfl
    | .g => unary .g (.var ⟨0, by decide⟩)
    | .f => binary .k (.var ⟨0, by decide⟩) (unary .g (.var ⟨0, by decide⟩))

theorem isNonerasing_hHom : hHom.IsNonerasing := by
  rw [TreeHom.isNonerasing_iff]
  intro σ; cases σ <;> rfl

theorem isNondeleting_hHom : hHom.IsNondeleting := by
  rw [TreeHom.isNondeleting_iff]
  intro σ i
  cases σ with
  | a => exact Fin.elim0 i
  | g =>
    have hi : i = ⟨0, by decide⟩ := fin_eq_zero_of_eq_one rfl i
    subst hi
    exact Finset.mem_biUnion.mpr ⟨⟨0, by decide⟩, Finset.mem_univ _, Finset.mem_singleton_self _⟩
  | f =>
    have hi : i = ⟨0, by decide⟩ := fin_eq_zero_of_eq_one rfl i
    subst hi
    exact Finset.mem_biUnion.mpr ⟨⟨0, by decide⟩, Finset.mem_univ _, Finset.mem_singleton_self _⟩

theorem injective_hHom : Function.Injective hHom.eval := by
  intro s₁
  induction s₁ with
  | var e => exact Empty.elim e
  | node σ₁ ch₁ ih =>
    intro s₂ hev
    cases s₂ with
    | var e => exact Empty.elim e
    | node σ₂ ch₂ =>
      cases σ₁ <;> cases σ₂
      · congr 1; funext i; exact Fin.elim0 i
      · simp [TreeHom.eval_node, hHom] at hev
      · simp [TreeHom.eval_node, hHom] at hev
      · simp [TreeHom.eval_node, hHom] at hev
      · have h0 : hHom.eval (ch₁ ⟨0, by decide⟩) = hHom.eval (ch₂ ⟨0, by decide⟩) := by
          rw [TreeHom.eval_node, TreeHom.eval_node] at hev
          dsimp only [hHom, unary] at hev
          rw [RankedTree.subst_node, RankedTree.subst_node] at hev
          have h := congrArg (fun t : GroundTree rkDeltaHom ↦ t.subtree [0]) hev
          rw [RankedTree.subtree_node_cons, RankedTree.subtree_node_cons] at h
          simp only [rkDeltaHom, Nat.zero_lt_one, ↓reduceDIte, RankedTree.subst_var,
            RankedTree.subtree_nil, Option.some.injEq] at h
          exact h
        congr 1; funext i
        have hi : i = ⟨0, by decide⟩ := fin_eq_zero_of_eq_one rfl i
        subst hi; exact ih ⟨0, by decide⟩ h0
      · simp [TreeHom.eval_node, hHom] at hev
      · simp [TreeHom.eval_node, hHom] at hev
      · simp [TreeHom.eval_node, hHom] at hev
      · have h0 : hHom.eval (ch₁ ⟨0, by decide⟩) = hHom.eval (ch₂ ⟨0, by decide⟩) := by
          rw [TreeHom.eval_node, TreeHom.eval_node] at hev
          dsimp only [hHom, binary] at hev
          rw [RankedTree.subst_node, RankedTree.subst_node] at hev
          have h := congrArg (fun t : GroundTree rkDeltaHom ↦ t.subtree [0]) hev
          rw [RankedTree.subtree_node_cons, RankedTree.subtree_node_cons] at h
          simp only [rkDeltaHom, Nat.zero_lt_two, ↓reduceDIte, ↓reduceIte,
            RankedTree.subst_var, RankedTree.subtree_nil, Option.some.injEq] at h
          exact h
        congr 1; funext i
        have hi : i = ⟨0, by decide⟩ := fin_eq_zero_of_eq_one rfl i
        subst hi; exact ih ⟨0, by decide⟩ h0

theorem isTetrisFree_hHom : hHom.IsTetrisFree := by
  rw [TreeHom.isTetrisFree_iff]
  intro s₁ s₂ hev
  obtain rfl := injective_hHom hev
  exact ⟨rfl, fun _ _ ↦ rfl⟩

private theorem hHom_eval_a :
    hHom.eval (leaf (rk := rkSigmaHom) .a rfl) = leaf .a rfl := by
  rw [TreeHom.eval_node]
  change (leaf (rk := rkDeltaHom) .a rfl).subst _ = leaf .a rfl
  rw [RankedTree.subst_node]
  congr 1; funext i; exact Fin.elim0 i

private theorem hHom_eval_g (t : GroundTree rkSigmaHom) :
    hHom.eval (unary .g t) = unary .g (hHom.eval t) := by
  rw [TreeHom.eval_node]
  change (RankedTree.node (rk := rkDeltaHom) .g
    (fun _ ↦ .var (⟨0, by decide⟩ : Fin (rkSigmaHom .g)))).subst _ = _
  rw [RankedTree.subst_node]
  congr 1

private theorem hHom_eval_f (t : GroundTree rkSigmaHom) :
    hHom.eval (unary .f t) = binary .k (hHom.eval t) (unary .g (hHom.eval t)) := by
  rw [TreeHom.eval_node]
  change (RankedTree.node (rk := rkDeltaHom) .k
    (fun i ↦ if i.val = 0 then .var (⟨0, by decide⟩ : Fin (rkSigmaHom .f))
      else unary .g (.var (⟨0, by decide⟩ : Fin (rkSigmaHom .f))))).subst _ = _
  rw [RankedTree.subst_node]
  congr 1; funext ⟨n, hn⟩
  rcases n with _ | _ | n
  · simp only [↓reduceIte, RankedTree.subst_var]
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, RankedTree.subst_node]
    congr 1
  · simp only [rkDeltaHom] at hn; omega

private abbrev rHomA : Rule rkSigmaHom Bool := Rule.mkWTA .a Fin.elim0 false
private abbrev rHomG : Rule rkSigmaHom Bool := Rule.mkWTA .g (fun _ ↦ false) false
private abbrev rHomF : Rule rkSigmaHom Bool := Rule.mkWTA .f (fun _ ↦ false) true

private def gnS : ℕ → GroundTree rkSigmaHom
  | 0 => leaf .a rfl
  | n + 1 => unary .g (gnS n)

private def gnD : ℕ → GroundTree rkDeltaHom
  | 0 => leaf .a rfl
  | n + 1 => unary .g (gnD n)

/-- Running `WTA` `A` over `ℕ` from Example `ex:hom image` (`main.tex:455-457`):
`a →₁ q`, `g(q) →₂ q`, `f(q) →₁ q_f` with `F = {q_f}`. -/
def A_hom : WTAh ℕ rkSigmaHom Bool where
  final := {true}
  rules := {rHomA, rHomG, rHomF}
  wt := fun r ↦ if r = rHomG then 2 else 1

theorem isWTA_A_hom : A_hom.IsWTA := by
  rw [WTAh.isWTA_iff]
  intro r hr
  dsimp only [A_hom] at hr
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl <;>
    exact ⟨Rule.isLinear_mkLinear _ _ _, Rule.isDepthOne_mkWTA _ _ _⟩

theorem avoidsZeroDivisors_A_hom : A_hom.AvoidsZeroDivisors :=
  WTAh.avoidsZeroDivisors_of_noZeroDivisors fun _ _ ↦ by dsimp only [A_hom]; split_ifs <;> omega

private theorem unique_validRun_A_hom :
    ∀ {ρ₁ ρ₂ : PreRun rkSigmaHom Bool},
      PreRun.IsValidRun A_hom.rules ρ₁ → PreRun.IsValidRun A_hom.rules ρ₂ →
      ρ₁.yield = ρ₂.yield → ρ₁ = ρ₂ := by
  intro ρ₁
  induction ρ₁ with
  | mk r₁ sub₁ ih =>
    intro ρ₂ hv₁ hv₂ hy
    cases ρ₂ with
    | mk r₂ sub₂ =>
      have hmk₁ := (PreRun.isValidRun_mk A_hom.rules r₁ sub₁).mp hv₁
      have hmk₂ := (PreRun.isValidRun_mk A_hom.rules r₂ sub₂).mp hv₂
      have hr_eq : r₁ = r₂ := by
        have hroot := congrArg (fun t : GroundTree rkSigmaHom ↦ t.symAt []) hy
        have hr₁ := hmk₁.1; have hr₂ := hmk₂.1
        dsimp only [A_hom] at hr₁ hr₂
        rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr₁ hr₂
        rcases hr₁ with rfl | rfl | rfl <;> rcases hr₂ with rfl | rfl | rfl
        · rfl
        · rw [yield_mk_of_lhs_wta (r := rHomA) rfl,
            yield_mk_of_lhs_wta (r := rHomG) rfl] at hroot; cases hroot
        · rw [yield_mk_of_lhs_wta (r := rHomA) rfl,
            yield_mk_of_lhs_wta (r := rHomF) rfl] at hroot; cases hroot
        · rw [yield_mk_of_lhs_wta (r := rHomG) rfl,
            yield_mk_of_lhs_wta (r := rHomA) rfl] at hroot; cases hroot
        · rfl
        · rw [yield_mk_of_lhs_wta (r := rHomG) rfl,
            yield_mk_of_lhs_wta (r := rHomF) rfl] at hroot; cases hroot
        · rw [yield_mk_of_lhs_wta (r := rHomF) rfl,
            yield_mk_of_lhs_wta (r := rHomA) rfl] at hroot; cases hroot
        · rw [yield_mk_of_lhs_wta (r := rHomF) rfl,
            yield_mk_of_lhs_wta (r := rHomG) rfl] at hroot; cases hroot
        · rfl
      subst hr_eq
      refine PreRun.mk_eq_of_eq rfl fun p hp _ ↦ ih p hp (hmk₁.2.2.2 p hp) (hmk₂.2.2.2 p hp) ?_
      have hs := congrArg (fun t : GroundTree rkSigmaHom ↦ t.subtree p) hy
      rw [PreRun.yield_mk, PreRun.yield_mk,
        RankedTree.subtree_substAtVarsDep_of_mem_posVar hp,
        RankedTree.subtree_substAtVarsDep_of_mem_posVar hp] at hs
      exact Option.some.inj hs

theorem isHomUnambiguous_A_hom : A_hom.IsHomUnambiguous hHom := by
  rw [WTAh.isHomUnambiguous_iff]
  intro s₁ s₂ hev ρ₁ ρ₂ hacc₁ hacc₂ hy₁ hy₂ p _
  obtain rfl := injective_hHom hev
  have hρ := unique_validRun_A_hom ((WTAh.isAcceptingRun_iff A_hom ρ₁).mp hacc₁).1
    ((WTAh.isAcceptingRun_iff A_hom ρ₂).mp hacc₂).1 (hy₁.trans hy₂.symm)
  subst hρ; rfl

private theorem hposA_hom : rHomA.lhs.posVar = ∅ := posVar_mkWTA_zero rfl Fin.elim0 false
private theorem hposG_hom : rHomG.lhs.posVar = {[0]} := posVar_mkWTA_one rfl false false
private theorem hposF_hom : rHomF.lhs.posVar = {[0]} := posVar_mkWTA_one rfl false true

private def runG_hom : ℕ → PreRun rkSigmaHom Bool
  | 0 => PreRun.mk rHomA fun _ hp ↦ False.elim (Finset.notMem_empty _ (hposA_hom ▸ hp))
  | n + 1 => PreRun.mk rHomG fun _ _ ↦ runG_hom n

/-- Joint-hypothesis non-vacuity witness for `cor:hom decid` (non-regular branch): the homomorphic
image `h_⟦A_hom⟧` of Example `ex:hom image` is not a regular tree series. -/
theorem not_isRegularSeries_homImage_A_hom :
    ¬ IsRegularSeries (TreeHom.homImage hHom A_hom.series) := by
  intro hreg_ser
  have hreg : IsRegular (Function.support (TreeHom.homImage hHom A_hom.series)) :=
    isRegular_support_of_isRegularSeries hreg_ser
  obtain ⟨nB, B, hB_lang⟩ := exists_dta_of_isRegular hreg
  have hgn_eval : ∀ n, hHom.eval (gnS n) = gnD n := by
    intro n
    induction n with
    | zero => exact hHom_eval_a
    | succ k ih => dsimp only [gnS, gnD]; rw [hHom_eval_g, ih]
  have hgnD_ht : ∀ n, (gnD n).height = n := by
    intro n
    induction n with
    | zero => dsimp only [gnD, leaf]; rw [RankedTree.height_node]; rfl
    | succ k ih =>
      dsimp only [gnD, unary]; rw [RankedTree.height_node]
      have hsup : Finset.univ.sup (fun _ : Fin 1 ↦ (gnD k).height + 1) = k + 1 := by
        rw [Finset.sup_const Finset.univ_nonempty, ih]
      exact hsup
  have hrunG : ∀ n, PreRun.IsValidRun A_hom.rules (runG_hom n) ∧
      (runG_hom n).yield = gnS n ∧ (runG_hom n).target = false := by
    intro n
    induction n with
    | zero =>
      exact ⟨isValidRun_mk_zero (Finset.mem_insert_self _ _) hposA_hom _,
        yield_mk_zero rHomA .a rfl rfl _, rfl⟩
    | succ k ih =>
      refine ⟨?_, ?_, rfl⟩
      · dsimp only [runG_hom]
        rw [PreRun.isValidRun_mk]
        refine ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), fun p hp ↦ ?_,
          fun _ _ _ _ _ ↦ rfl, fun _ _ ↦ ih.1⟩
        rw [hposG_hom, Finset.mem_singleton] at hp; subst hp
        rw [ih.2.2]; rfl
      · dsimp only [runG_hom, gnS]
        rw [yield_mk_unary rHomG .g false rfl rfl _
          (by rw [hposG_hom]; exact Finset.mem_singleton_self _), ih.2.1]
  have hdiag_mem : ∀ n, binary .k (gnD n) (gnD (n + 1)) ∈ B.language := by
    intro n
    rw [hB_lang, Function.mem_support,
      TreeHom.homImage_eq_sum_preimageFinset isNonerasing_hHom isNondeleting_hHom]
    let sn := unary .f (gnS n)
    have hsn_eval : hHom.eval sn = binary .k (gnD n) (gnD (n + 1)) := by
      dsimp only [sn, gnD]; rw [hHom_eval_f, hgn_eval n]
    have hsn_mem : sn ∈ hHom.preimageFinset (binary .k (gnD n) (gnD (n + 1))) :=
      (TreeHom.mem_preimageFinset isNonerasing_hHom isNondeleting_hHom).mpr hsn_eval
    have hsn_ne : A_hom.series sn ≠ 0 := by
      let ρn : PreRun rkSigmaHom Bool := PreRun.mk rHomF fun _ _ ↦ runG_hom n
      have hvn : PreRun.IsValidRun A_hom.rules ρn := by
        rw [PreRun.isValidRun_mk]
        refine ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
          fun p hp ↦ ?_, fun _ _ _ _ _ ↦ rfl, fun _ _ ↦ (hrunG n).1⟩
        rw [hposF_hom, Finset.mem_singleton] at hp; subst hp
        rw [(hrunG n).2.2]; rfl
      have hyn : ρn.yield = sn := by
        dsimp only [ρn, sn]
        rw [yield_mk_unary rHomF .f false rfl rfl _
          (by rw [hposF_hom]; exact Finset.mem_singleton_self _), (hrunG n).2.1]
      have haccn : A_hom.IsAcceptingRun ρn := (WTAh.isAcceptingRun_iff A_hom ρn).mpr
        ⟨hvn, (WTAh.avoidsZeroDivisors_iff A_hom).mp avoidsZeroDivisors_A_hom ρn hvn,
          Finset.mem_singleton_self true⟩
      rw [WTAh.series_eq_sum_acceptingRuns]
      intro h0
      have hmem := (WTAh.mem_acceptingRuns A_hom sn ρn).mpr ⟨haccn, hyn⟩
      exact (WTAh.avoidsZeroDivisors_iff A_hom).mp avoidsZeroDivisors_A_hom ρn hvn
        ((Finset.sum_eq_zero_iff.mp h0) ρn hmem)
    intro hsum0
    exact hsn_ne ((Finset.sum_eq_zero_iff.mp hsum0) sn hsn_mem)
  have hcard : Fintype.card (Finset (Fin nB)) <
      Fintype.card (Fin (Fintype.card (Finset (Fin nB)) + 1)) := by
    simp
  obtain ⟨a, b, hab_ne, hev_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card (Finset (Fin nB)) + 1) ↦ B.eval (gnD i.val)) hcard
  have hcross : binary .k (gnD a.val) (gnD (b.val + 1)) ∈ B.language := by
    have hb_mem := hdiag_mem b.val
    rw [DTA.mem_language_iff] at hb_mem ⊢
    have hkeq : B.eval (binary .k (gnD a.val) (gnD (b.val + 1))) =
        B.eval (binary .k (gnD b.val) (gnD (b.val + 1))) := by
      simp only [DTA.eval_node]
      refine congrArg (B.delta .k) (funext fun ⟨j, hj⟩ ↦ ?_)
      rcases j with _ | _ | j
      · exact hev_eq
      · rfl
      · simp only [rkDeltaHom] at hj; omega
    rwa [hkeq]
  rw [hB_lang, Function.mem_support,
    TreeHom.homImage_eq_sum_preimageFinset isNonerasing_hHom isNondeleting_hHom] at hcross
  obtain ⟨s, hs_mem, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcross
  have hs_ev := (TreeHom.mem_preimageFinset isNonerasing_hHom isNondeleting_hHom).mp hs_mem
  cases s with
  | var e => exact Empty.elim e
  | node σ ch =>
    cases σ with
    | a => simp [TreeHom.eval_node, hHom] at hs_ev
    | g => simp [TreeHom.eval_node, hHom] at hs_ev
    | f =>
      let t₀ : GroundTree rkSigmaHom := ch ⟨0, Nat.zero_lt_one⟩
      have hch : RankedTree.node SigmaHom.f ch = unary .f t₀ := by
        congr 1; funext i; dsimp only [t₀]; rw [fin_eq_zero_of_eq_one rfl i]; rfl
      rw [hch, hHom_eval_f] at hs_ev
      have h0 := congrArg (fun t : GroundTree rkDeltaHom ↦ t.subtree [0]) hs_ev
      rw [RankedTree.subtree_node_cons, RankedTree.subtree_node_cons] at h0
      have hlt0k : 0 < rkDeltaHom DeltaHom.k := by decide
      simp only [hlt0k, ↓reduceDIte, ↓reduceIte, RankedTree.subtree_nil, Option.some.injEq] at h0
      have h1 := congrArg (fun t : GroundTree rkDeltaHom ↦ t.subtree [1]) hs_ev
      rw [RankedTree.subtree_node_cons, RankedTree.subtree_node_cons] at h1
      have hlt1k : 1 < rkDeltaHom DeltaHom.k := by decide
      simp only [hlt1k, ↓reduceDIte, Nat.one_ne_zero, ↓reduceIte, RankedTree.subtree_nil,
        Option.some.injEq] at h1
      have h1' := congrArg (fun t : GroundTree rkDeltaHom ↦ t.subtree [0]) h1
      dsimp only [gnD, unary] at h1'
      rw [RankedTree.subtree_node_cons, RankedTree.subtree_node_cons] at h1'
      have hlt0g : 0 < rkDeltaHom DeltaHom.g := by decide
      simp only [hlt0g, ↓reduceDIte, RankedTree.subtree_nil, Option.some.injEq] at h1'
      have hgd : gnD a.val = gnD b.val := h0.symm.trans h1'
      have hht := congrArg RankedTree.height hgd
      rw [hgnD_ht a.val, hgnD_ht b.val] at hht
      exact hab_ne (Fin.ext hht)

/-- Regular variant `A_homReg` of `A_hom` (omitting the `g(q) →₂ q` loop), recognizing only `f(a)`
with weight `1`, so `h_⟦A_homReg⟧` is a regular tree series (supported on `{k(a, g(a))}`). -/
def A_homReg : WTAh ℕ rkSigmaHom Bool where
  final := {true}
  rules := {rHomA, rHomF}
  wt := fun _ ↦ 1

theorem isWTA_A_homReg : A_homReg.IsWTA := by
  rw [WTAh.isWTA_iff]
  intro r hr
  dsimp only [A_homReg] at hr
  rw [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl <;> exact ⟨Rule.isLinear_mkLinear _ _ _, Rule.isDepthOne_mkWTA _ _ _⟩

theorem avoidsZeroDivisors_A_homReg : A_homReg.AvoidsZeroDivisors :=
  WTAh.avoidsZeroDivisors_of_noZeroDivisors fun _ _ ↦ one_ne_zero

theorem isHomUnambiguous_A_homReg : A_homReg.IsHomUnambiguous hHom := by
  rw [WTAh.isHomUnambiguous_iff]
  intro s₁ s₂ hev ρ₁ ρ₂ hacc₁ hacc₂ hy₁ hy₂ p _
  have hsub : A_homReg.rules ⊆ A_hom.rules := by
    intro r hr; dsimp only [A_homReg, A_hom] at hr ⊢
    rw [Finset.mem_insert, Finset.mem_singleton] at hr
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    rcases hr with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
  have hlift : ∀ {ρ : PreRun rkSigmaHom Bool},
      PreRun.IsValidRun A_homReg.rules ρ → PreRun.IsValidRun A_hom.rules ρ := by
    intro ρ
    induction ρ with
    | mk r sub ih =>
      intro hv
      have hmk := (PreRun.isValidRun_mk _ r sub).mp hv
      exact (PreRun.isValidRun_mk _ r sub).mpr ⟨hsub hmk.1, hmk.2.1, hmk.2.2.1,
        fun q hq ↦ ih q hq (hmk.2.2.2 q hq)⟩
  obtain rfl := injective_hHom hev
  have hρ := unique_validRun_A_hom (hlift ((WTAh.isAcceptingRun_iff A_homReg ρ₁).mp hacc₁).1)
    (hlift ((WTAh.isAcceptingRun_iff A_homReg ρ₂).mp hacc₂).1) (hy₁.trans hy₂.symm)
  subst hρ; rfl

/-- Joint-hypothesis non-vacuity witness for `cor:hom decid` (regular branch): `h_⟦A_homReg⟧` is
regular (supported on the finite singleton `{k(a, g(a))}`). -/
theorem isRegularSeries_homImage_A_homReg :
    IsRegularSeries (TreeHom.homImage hHom A_homReg.series) := by
  rw [← series_homImageWTAh A_homReg isWTA_A_homReg hHom isNonerasing_hHom isNondeleting_hHom]
  have hunamb : (homImageWTAh A_homReg isWTA_A_homReg hHom isNonerasing_hHom).IsUnambiguous :=
    isUnambiguous_homImageWTAh A_homReg isWTA_A_homReg hHom isNonerasing_hHom isNondeleting_hHom
      isTetrisFree_hHom isHomUnambiguous_A_homReg
  rw [WTAh.isRegularSeries_iff_isRegular_support _ none
    (isEqRestricted_homImageWTAh A_homReg isWTA_A_homReg hHom isNonerasing_hHom) hunamb]
  let t0 : GroundTree rkDeltaHom := binary .k (leaf .a rfl) (unary .g (leaf .a rfl))
  have hsupp : Function.support
      (homImageWTAh A_homReg isWTA_A_homReg hHom isNonerasing_hHom).series = {t0} := by
    rw [series_homImageWTAh A_homReg isWTA_A_homReg hHom isNonerasing_hHom isNondeleting_hHom]
    ext t
    rw [Function.mem_support, Set.mem_singleton_iff]
    let s0 : GroundTree rkSigmaHom := unary .f (leaf .a rfl)
    have hs0_eval : hHom.eval s0 = t0 := by
      dsimp only [s0, t0]; rw [hHom_eval_f, hHom_eval_a]
    have hser_only : ∀ s : GroundTree rkSigmaHom, A_homReg.series s = if s = s0 then 1 else 0 := by
      intro s
      rw [WTAh.series_eq_sum_acceptingRuns]
      by_cases hs : s = s0
      · subst hs
        let r0 : PreRun rkSigmaHom Bool := PreRun.mk rHomF fun _ _ ↦
          PreRun.mk rHomA fun _ hp ↦ False.elim (Finset.notMem_empty _ (hposA_hom ▸ hp))
        have hr0_val : PreRun.IsValidRun A_homReg.rules r0 := by
          rw [PreRun.isValidRun_mk]
          refine ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
            fun p hp ↦ ?_, fun _ _ _ _ _ ↦ rfl,
            fun _ _ ↦ isValidRun_mk_zero (Finset.mem_insert_self _ _) hposA_hom _⟩
          rw [hposF_hom, Finset.mem_singleton] at hp; subst hp; rfl
        have hr0_y : r0.yield = s0 := by
          dsimp only [r0, s0]
          rw [yield_mk_unary rHomF .f false rfl rfl _
            (by rw [hposF_hom]; exact Finset.mem_singleton_self _), yield_mk_zero rHomA .a rfl rfl]
        have hr0_wt : A_homReg.runWeight r0 = 1 := by
          rw [WTAh.runWeight_mk]
          change 1 * _ = 1; rw [one_mul]
          refine Finset.prod_eq_one fun _ _ ↦ ?_
          rw [WTAh.runWeight_mk]
          change 1 * _ = 1; rw [one_mul]
          refine Finset.prod_eq_one fun ⟨_, hq⟩ _ ↦
            False.elim (Finset.notMem_empty _ (hposA_hom ▸ hq))
        have hr0_mem : r0 ∈ A_homReg.acceptingRuns s0 :=
          (WTAh.mem_acceptingRuns A_homReg s0 r0).mpr
            ⟨(WTAh.isAcceptingRun_iff A_homReg r0).mpr
              ⟨hr0_val, hr0_wt ▸ one_ne_zero, Finset.mem_singleton_self true⟩, hr0_y⟩
        have hsing : A_homReg.acceptingRuns s0 = {r0} := by
          ext ρ
          rw [Finset.mem_singleton]
          refine ⟨fun hρ ↦ ?_, fun h ↦ h ▸ hr0_mem⟩
          obtain ⟨hacc, hy⟩ := (WTAh.mem_acceptingRuns A_homReg s0 ρ).mp hρ
          have hsub : A_homReg.rules ⊆ A_hom.rules := by
            intro r hr; dsimp only [A_homReg, A_hom] at hr ⊢
            rw [Finset.mem_insert, Finset.mem_singleton] at hr
            rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
            rcases hr with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inr rfl)
          have hlift : ∀ {τ : PreRun rkSigmaHom Bool},
              PreRun.IsValidRun A_homReg.rules τ → PreRun.IsValidRun A_hom.rules τ := by
            intro τ
            induction τ with
            | mk r sub ih =>
              intro hv; have hmk := (PreRun.isValidRun_mk _ r sub).mp hv
              exact (PreRun.isValidRun_mk _ r sub).mpr ⟨hsub hmk.1, hmk.2.1, hmk.2.2.1,
                fun q hq ↦ ih q hq (hmk.2.2.2 q hq)⟩
          exact unique_validRun_A_hom (hlift ((WTAh.isAcceptingRun_iff A_homReg ρ).mp hacc).1)
            (hlift hr0_val) (hy.trans hr0_y.symm)
        rw [hsing, Finset.sum_singleton, hr0_wt]; simp
      · simp only [hs, ↓reduceIte]
        refine Finset.sum_eq_zero fun ρ hρ ↦ ?_
        exfalso
        obtain ⟨hacc, hy⟩ := (WTAh.mem_acceptingRuns A_homReg s ρ).mp hρ
        obtain ⟨hval, _, hfin⟩ := (WTAh.isAcceptingRun_iff A_homReg ρ).mp hacc
        cases ρ with
        | mk r sub =>
          have hmk := (PreRun.isValidRun_mk _ r sub).mp hval
          have hr_f : r = rHomF := by
            have hr := hmk.1; dsimp only [A_homReg] at hr
            rw [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl
            · have hfalse : false = true := Finset.mem_singleton.mp hfin
              cases hfalse
            · rfl
          subst hr_f
          have hp0 : [0] ∈ rHomF.lhs.posVar := by rw [hposF_hom]; exact Finset.mem_singleton_self _
          cases hsub0 : sub [0] hp0 with
          | mk r_ch sub_ch =>
            have hmk_ch := (PreRun.isValidRun_mk _ r_ch sub_ch).mp (hsub0 ▸ hmk.2.2.2 [0] hp0)
            have htg_ch : r_ch.target = false := by
              have h1 := hmk.2.1 [0] hp0
              rw [hsub0, PreRun.target_mk] at h1
              exact Option.some.inj h1.symm
            have hr_a : r_ch = rHomA := by
              have hr := hmk_ch.1; dsimp only [A_homReg] at hr
              rw [Finset.mem_insert, Finset.mem_singleton] at hr
              rcases hr with rfl | rfl
              · rfl
              · cases htg_ch
            subst hr_a
            have hy_eq : (PreRun.mk rHomF sub).yield = s0 := by
              dsimp only [s0]
              rw [yield_mk_unary rHomF .f false rfl rfl sub hp0, hsub0,
                yield_mk_zero rHomA .a rfl rfl]
            exact hs (hy.symm.trans hy_eq)
    rw [TreeHom.homImage_eq_sum_preimageFinset isNonerasing_hHom isNondeleting_hHom]
    constructor
    · intro hne
      obtain ⟨s, hs_mem, hs_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hs0 : s = s0 := by
        by_contra hns
        exact hs_ne (by rw [hser_only s]; simp only [hns, ↓reduceIte])
      subst hs0
      exact ((TreeHom.mem_preimageFinset isNonerasing_hHom isNondeleting_hHom).mp
        hs_mem).symm.trans hs0_eval
    · intro ht
      have hmem : s0 ∈ hHom.preimageFinset t :=
        (TreeHom.mem_preimageFinset isNonerasing_hHom isNondeleting_hHom).mpr
          (hs0_eval.trans ht.symm)
      rw [Finset.sum_eq_single s0 (fun s _ hns ↦ by rw [hser_only s]; simp only [hns, ↓reduceIte])
        (fun hnot ↦ False.elim (hnot hmem)), hser_only s0]
      simp only [↓reduceIte]
      exact one_ne_zero
  rw [hsupp]
  let r0 : Rule rkDeltaHom (Fin 3) := Rule.mkWTA .a Fin.elim0 0
  let r1 : Rule rkDeltaHom (Fin 3) := Rule.mkWTA .g (fun _ ↦ 0) 1
  let r2 : Rule rkDeltaHom (Fin 3) := Rule.mkWTA .k (fun i ↦ if i.val = 0 then 0 else 1) 2
  have hpos0 : r0.lhs.posVar = ∅ := posVar_mkWTA_zero rfl Fin.elim0 0
  have hpos1 : r1.lhs.posVar = {[0]} := posVar_mkWTA_one rfl 0 1
  have hpos2 : r2.lhs.posVar = {[0], [1]} := by
    ext p
    simp only [r2, Rule.mkWTA_lhs, RankedTree.posVar_node, RankedTree.posVar_var,
      Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_singleton,
      Finset.mem_insert]
    constructor
    · rintro ⟨⟨n, hn⟩, _, rfl, rfl⟩
      rcases n with _ | _ | n
      · exact Or.inl rfl
      · exact Or.inr rfl
      · simp only [rkDeltaHom] at hn; omega
    · rintro (rfl | rfl)
      · exact ⟨⟨0, by decide⟩, [], rfl, rfl⟩
      · exact ⟨⟨1, by decide⟩, [], rfl, rfl⟩
  let U0 : TAHom rkDeltaHom (Fin 3) :=
    { final := {2}
      rules := {r0, r1, r2}
      hom_cond := fun r hr p₁ p₂ hrel ↦ by
        have hlin : r.IsLinear := by
          rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl | rfl <;> exact Rule.isLinear_mkLinear _ _ _
        have h12 : p₁ = p₂ := (Rule.isLinear_iff r).mp hlin (p₁, p₂) hrel
        subst h12; rfl }
  refine (isRegular_iff _).mpr ⟨3, U0, ?_, ?_⟩
  · rw [TAHom.isTA_iff]
    intro r hr; dsimp only [U0] at hr
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;>
      exact ⟨Rule.isLinear_mkLinear _ _ _, Rule.isDepthOne_mkWTA _ _ _⟩
  · ext t
    rw [TAHom.mem_language_iff_exists_run, Set.mem_singleton_iff]
    have hst : ∀ (ρ : PreRun rkDeltaHom (Fin 3)), PreRun.IsValidRun U0.rules ρ →
        (ρ.target = 0 → ρ.yield = leaf .a rfl) ∧
        (ρ.target = 1 → ρ.yield = unary .g (leaf .a rfl)) ∧
        (ρ.target = 2 → ρ.yield = t0) := by
      intro ρ
      induction ρ with
      | mk r sub ih =>
        intro hv
        have hmk := (PreRun.isValidRun_mk U0.rules r sub).mp hv
        have hr := hmk.1; dsimp only [U0] at hr
        rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl
        · refine ⟨fun _ ↦ ?_, fun h ↦ (by cases h), fun h ↦ (by cases h)⟩
          exact yield_mk_zero r0 .a rfl rfl sub
        · refine ⟨fun h ↦ (by cases h), fun _ ↦ ?_, fun h ↦ (by cases h)⟩
          have hp0 : [0] ∈ r1.lhs.posVar := by rw [hpos1]; exact Finset.mem_singleton_self _
          rw [yield_mk_unary r1 .g 0 rfl rfl sub hp0]
          congr 1
          have htg0 : (sub [0] hp0).target = 0 :=
            (by simpa [r1, Rule.mkWTA_lhs] using (hmk.2.1 [0] hp0).symm :
              0 < rkDeltaHom DeltaHom.g ∧ (sub [0] hp0).target = 0).2
          exact (ih [0] hp0 (hmk.2.2.2 [0] hp0)).1 htg0
        · refine ⟨fun h ↦ (by cases h), fun h ↦ (by cases h), fun _ ↦ ?_⟩
          rw [yield_mk_of_lhs_wta (r := r2) rfl]
          congr 1; funext ⟨n, hn⟩
          rcases n with _ | _ | n
          · simp only [↓reduceIte]
            have hp0 : [0] ∈ r2.lhs.posVar := by rw [hpos2]; exact Finset.mem_insert_self _ _
            have htg0 : (sub [0] hp0).target = 0 :=
              (by simpa [r2, Rule.mkWTA_lhs] using (hmk.2.1 [0] hp0).symm :
                0 < rkDeltaHom DeltaHom.k ∧ (sub [0] hp0).target = 0).2
            exact (ih [0] hp0 (hmk.2.2.2 [0] hp0)).1 htg0
          · simp only [Nat.add_one_ne_zero, ↓reduceIte]
            have hp1 : [1] ∈ r2.lhs.posVar := by
              rw [hpos2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            have htg1 : (sub [1] hp1).target = 1 :=
              (by simpa [r2, Rule.mkWTA_lhs] using (hmk.2.1 [1] hp1).symm :
                1 < rkDeltaHom DeltaHom.k ∧ (sub [1] hp1).target = 1).2
            exact (ih [1] hp1 (hmk.2.2.2 [1] hp1)).2.1 htg1
          · simp only [rkDeltaHom] at hn; omega
    constructor
    · rintro ⟨ρ, hv, rfl, hfin⟩
      have htg : ρ.target = 2 := Finset.mem_singleton.mp hfin
      exact (hst ρ hv).2.2 htg
    · rintro rfl
      let ρ0 : PreRun rkDeltaHom (Fin 3) :=
        PreRun.mk r0 fun _ hp ↦ False.elim (Finset.notMem_empty _ (hpos0 ▸ hp))
      let ρ1 : PreRun rkDeltaHom (Fin 3) := PreRun.mk r1 fun _ _ ↦ ρ0
      let ρ2 : PreRun rkDeltaHom (Fin 3) := PreRun.mk r2 fun p _ ↦ if p = [0] then ρ0 else ρ1
      have hv0 : PreRun.IsValidRun U0.rules ρ0 :=
        isValidRun_mk_zero (Finset.mem_insert_self _ _) hpos0 _
      have hv1 : PreRun.IsValidRun U0.rules ρ1 := by
        rw [PreRun.isValidRun_mk]
        refine ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), fun p hp ↦ ?_,
          fun _ _ _ _ _ ↦ rfl, fun _ _ ↦ hv0⟩
        rw [hpos1, Finset.mem_singleton] at hp; subst hp; rfl
      have hv2 : PreRun.IsValidRun U0.rules ρ2 := by
        rw [PreRun.isValidRun_mk]
        refine ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
          fun p hp ↦ ?_, fun p₁ _ p₂ _ hrel ↦ ?_, fun p _ ↦ ?_⟩
        · rw [hpos2, Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl <;> rfl
        · have h12 : p₁ = p₂ :=
            (Rule.isLinear_iff r2).mp (Rule.isLinear_mkLinear _ _ _) (p₁, p₂) hrel
          rw [h12]
        · split_ifs <;> assumption
      exact ⟨ρ2, hv2, (hst ρ2 hv2).2.2 rfl, Finset.mem_singleton_self 2⟩

/-! ### 3. Section 5 Counterexamples (`main.tex:981-1037`) -/

/-- The arctic semiring `𝔸 = (ℕ ∪ {-∞}, max, +, -∞, 0)` used in `main.tex:986-1009`. -/
inductive ArcticNat : Type
  | negInf
  | fin (n : ℕ)
  deriving DecidableEq

namespace ArcticNat

instance : Zero ArcticNat := ⟨.negInf⟩
instance : One ArcticNat := ⟨.fin 0⟩

instance : Add ArcticNat where
  add
    | .negInf, x => x
    | x, .negInf => x
    | .fin a, .fin b => .fin (max a b)

instance : Mul ArcticNat where
  mul
    | .negInf, _ => .negInf
    | _, .negInf => .negInf
    | .fin a, .fin b => .fin (a + b)

instance : CommSemiring ArcticNat where
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> simp [HAdd.hAdd, Add.add, max_assoc]
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> simp [HAdd.hAdd, Add.add, max_comm]
  nsmul := nsmulRec
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> simp [HMul.hMul, Mul.mul, Nat.add_assoc]
  one_mul a := by cases a <;> first | rfl | exact congrArg fin (Nat.zero_add _)
  mul_one a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> simp [HMul.hMul, Mul.mul, Nat.add_comm]
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  left_distrib a b c := by
    cases a <;> cases b <;> cases c <;> first | rfl | exact congrArg fin (by omega)
  right_distrib a b c := by
    cases a <;> cases b <;> cases c <;> first | rfl | exact congrArg fin (by omega)

instance : Nontrivial ArcticNat := ⟨⟨.negInf, .fin 0, fun h ↦ by cases h⟩⟩

instance : Subsingleton (AddUnits ArcticNat) where
  allEq u v := by
    apply AddUnits.ext
    have h0 : ∀ w : AddUnits ArcticNat, w.val = .negInf := fun w ↦ by
      have h := w.val_neg
      cases hv : w.val with
      | negInf => rfl
      | fin a =>
        cases hn : w.neg with
        | negInf => rw [hv, hn] at h; cases h
        | fin b => rw [hv, hn] at h; cases h
    exact (h0 u).trans (h0 v).symm

end ArcticNat

private abbrev rArcA : Rule rkSigmaTetris Bool := Rule.mkWTA .a Fin.elim0 false
private abbrev rArcB : Rule rkSigmaTetris Bool := Rule.mkWTA .b Fin.elim0 true
private abbrev rArcGa : Rule rkSigmaTetris Bool := Rule.mkWTA .g (fun _ ↦ false) false
private abbrev rArcGb : Rule rkSigmaTetris Bool := Rule.mkWTA .g (fun _ ↦ true) true

/-- Counterexample `A` over the arctic semiring `𝔸` (`main.tex:985-1009`): unambiguous, with
tetris-free `hTetris`, but not `hTetris`-unambiguous, yielding an ambiguous `homImageWTAh`. -/
def A_notHUnamb : WTAh ArcticNat rkSigmaTetris Bool where
  final := {false, true}
  rules := {rArcA, rArcB, rArcGa, rArcGb}
  wt := fun r ↦ if r = rArcGa then .fin 1 else if r = rArcGb then .fin 2 else .fin 0

theorem isWTA_A_notHUnamb : A_notHUnamb.IsWTA := by
  rw [WTAh.isWTA_iff]
  intro r hr
  dsimp only [A_notHUnamb] at hr
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl <;>
    exact ⟨Rule.isLinear_mkLinear _ _ _, Rule.isDepthOne_mkWTA _ _ _⟩

theorem not_isUnambiguous_homImage_A_notHUnamb :
    ¬ (homImageWTAh A_notHUnamb isWTA_A_notHUnamb hTetris isNonerasing_hTetris).IsUnambiguous := by
  intro hunamb
  let A' := homImageWTAh A_notHUnamb isWTA_A_notHUnamb hTetris isNonerasing_hTetris
  have hposA : rArcA.lhs.posVar = ∅ := posVar_mkWTA_zero rfl Fin.elim0 false
  have hposB : rArcB.lhs.posVar = ∅ := posVar_mkWTA_zero rfl Fin.elim0 true
  let ρ_a : PreRun rkSigmaTetris Bool :=
    PreRun.mk rArcA fun _ hp ↦ False.elim (Finset.notMem_empty _ (hposA ▸ hp))
  let ρ_b : PreRun rkSigmaTetris Bool :=
    PreRun.mk rArcB fun _ hp ↦ False.elim (Finset.notMem_empty _ (hposB ▸ hp))
  have hva : PreRun.IsValidRun A_notHUnamb.rules ρ_a :=
    isValidRun_mk_zero (Finset.mem_insert_self _ _) hposA _
  have hvb : PreRun.IsValidRun A_notHUnamb.rules ρ_b :=
    isValidRun_mk_zero (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hposB _
  let ϑ₁ := homRun A_notHUnamb isWTA_A_notHUnamb hTetris isNonerasing_hTetris ρ_a hva
  let ϑ₂ := homRun A_notHUnamb isWTA_A_notHUnamb hTetris isNonerasing_hTetris ρ_b hvb
  have hzd : A_notHUnamb.AvoidsZeroDivisors := by
    rw [WTAh.avoidsZeroDivisors_iff]
    intro ρ
    induction ρ with
    | mk r sub ih =>
      intro hv
      have hmk := (PreRun.isValidRun_mk _ r sub).mp hv
      rw [WTAh.runWeight_mk]
      have hw : A_notHUnamb.wt r ≠ 0 := by
        dsimp only [A_notHUnamb]; split_ifs <;> intro h <;> cases h
      have hne_mul : ∀ x y : ArcticNat, x ≠ 0 → y ≠ 0 → x * y ≠ 0 := by
        intro x y hx hy
        cases x <;> cases y <;>
          first | exact (hx rfl).elim | exact (hy rfl).elim | exact fun h ↦ by cases h
      refine hne_mul _ _ hw ?_
      have hprod : ∀ s : Finset { p // p ∈ r.lhs.posVar },
          (∀ x ∈ s, A_notHUnamb.runWeight (sub x.1 x.2) ≠ 0) →
          ∏ x ∈ s, A_notHUnamb.runWeight (sub x.1 x.2) ≠ 0 := by
        classical
        intro s
        induction s using Finset.induction with
        | empty => intro _; rw [Finset.prod_empty]; intro h; cases h
        | insert a s ha ihs =>
          intro hall; rw [Finset.prod_insert ha]
          exact hne_mul _ _ (hall a (Finset.mem_insert_self a s))
            (ihs fun x hx ↦ hall x (Finset.mem_insert_of_mem hx))
      exact hprod _ fun x _ ↦ ih x.1 x.2 (hmk.2.2.2 x.1 x.2)
  have hzd' := avoidsZeroDivisors_homImageWTAh A_notHUnamb isWTA_A_notHUnamb hzd hTetris
    isNonerasing_hTetris isNondeleting_hTetris
  have hacc₁ : A'.IsAcceptingRun ϑ₁ := (WTAh.isAcceptingRun_iff A' ϑ₁).mpr
    ⟨isValidRun_homRun _ _ _ _ ρ_a hva,
      (WTAh.avoidsZeroDivisors_iff A').mp hzd' ϑ₁ (isValidRun_homRun _ _ _ _ ρ_a hva), by
      rw [target_homRun, homImageWTAh_final]
      exact Finset.mem_image_of_mem some (Finset.mem_insert_self false {true})⟩
  have hacc₂ : A'.IsAcceptingRun ϑ₂ := (WTAh.isAcceptingRun_iff A' ϑ₂).mpr
    ⟨isValidRun_homRun _ _ _ _ ρ_b hvb,
      (WTAh.avoidsZeroDivisors_iff A').mp hzd' ϑ₂ (isValidRun_homRun _ _ _ _ ρ_b hvb), by
      rw [target_homRun, homImageWTAh_final]
      exact Finset.mem_image_of_mem some
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self true))⟩
  have hy : ϑ₁.yield = ϑ₂.yield := by
    rw [yield_homRun, yield_homRun]
    have hy_a : ρ_a.yield = leaf .a rfl := yield_mk_zero rArcA .a rfl rfl _
    have hy_b : ρ_b.yield = leaf .b rfl := yield_mk_zero rArcB .b rfl rfl _
    rw [hy_a, hy_b, hTetris_eval_a, hTetris_eval_b]
  have heq := (WTAh.isUnambiguous_iff A').mp hunamb ϑ₁.yield ϑ₁ ϑ₂ hacc₁ hacc₂ rfl hy.symm
  have htg := congrArg PreRun.target heq
  rw [target_homRun, target_homRun] at htg
  cases htg

private abbrev rHatA : Rule rkSigmaTetris Unit := Rule.mkWTA .a Fin.elim0 ()
private abbrev rHatB : Rule rkSigmaTetris Unit := Rule.mkWTA .b Fin.elim0 ()
private abbrev rHatG : Rule rkSigmaTetris Unit := Rule.mkWTA .g (fun _ ↦ ()) ()

/-- Counterexample `Â` over `ℕ` (`main.tex:1014-1037`): 1-state deterministic `WTA` with
non-tetris-free `hHatTetris`, yielding an ambiguous `homImageWTAh` on `k(c, c)`. -/
def A_hat : WTAh ℕ rkSigmaTetris Unit where
  final := {()}
  rules := {rHatA, rHatB, rHatG}
  wt := fun r ↦ if r = rHatA then 2 else if r = rHatB then 3 else 1

theorem isWTA_A_hat : A_hat.IsWTA := by
  rw [WTAh.isWTA_iff]
  intro r hr
  dsimp only [A_hat] at hr
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl <;>
    exact ⟨Rule.isLinear_mkLinear _ _ _, Rule.isDepthOne_mkWTA _ _ _⟩

theorem not_isUnambiguous_homImage_A_hat :
    ¬ (homImageWTAh A_hat isWTA_A_hat hHatTetris isNonerasing_hHatTetris).IsUnambiguous := by
  intro hunamb
  let A' := homImageWTAh A_hat isWTA_A_hat hHatTetris isNonerasing_hHatTetris
  have hposA : rHatA.lhs.posVar = ∅ := posVar_mkWTA_zero rfl Fin.elim0 ()
  have hposB : rHatB.lhs.posVar = ∅ := posVar_mkWTA_zero rfl Fin.elim0 ()
  have hposG : rHatG.lhs.posVar = {[0]} := posVar_mkWTA_one rfl () ()
  let ρ_a : PreRun rkSigmaTetris Unit :=
    PreRun.mk rHatA fun _ hp ↦ False.elim (Finset.notMem_empty _ (hposA ▸ hp))
  let ρ_ga : PreRun rkSigmaTetris Unit := PreRun.mk rHatG fun _ _ ↦ ρ_a
  let ρ_b : PreRun rkSigmaTetris Unit :=
    PreRun.mk rHatB fun _ hp ↦ False.elim (Finset.notMem_empty _ (hposB ▸ hp))
  have hva : PreRun.IsValidRun A_hat.rules ρ_a :=
    isValidRun_mk_zero (Finset.mem_insert_self _ _) hposA _
  have hvga : PreRun.IsValidRun A_hat.rules ρ_ga := by
    rw [PreRun.isValidRun_mk]
    refine ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
      fun p hp ↦ ?_, fun _ _ _ _ _ ↦ rfl, fun _ _ ↦ hva⟩
    rw [hposG, Finset.mem_singleton] at hp; subst hp; rfl
  have hvb : PreRun.IsValidRun A_hat.rules ρ_b :=
    isValidRun_mk_zero (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hposB _
  let ϑ₁ := homRun A_hat isWTA_A_hat hHatTetris isNonerasing_hHatTetris ρ_ga hvga
  let ϑ₂ := homRun A_hat isWTA_A_hat hHatTetris isNonerasing_hHatTetris ρ_b hvb
  have hzd : A_hat.AvoidsZeroDivisors :=
    WTAh.avoidsZeroDivisors_of_noZeroDivisors fun _ _ ↦ by dsimp only [A_hat]; split_ifs <;> omega
  have hzd' := avoidsZeroDivisors_homImageWTAh A_hat isWTA_A_hat hzd hHatTetris
    isNonerasing_hHatTetris isNondeleting_hHatTetris
  have hacc₁ : A'.IsAcceptingRun ϑ₁ := (WTAh.isAcceptingRun_iff A' ϑ₁).mpr
    ⟨isValidRun_homRun _ _ _ _ ρ_ga hvga,
      (WTAh.avoidsZeroDivisors_iff A').mp hzd' ϑ₁ (isValidRun_homRun _ _ _ _ ρ_ga hvga), by
      rw [target_homRun, homImageWTAh_final]
      exact Finset.mem_image_of_mem some (Finset.mem_singleton_self ())⟩
  have hacc₂ : A'.IsAcceptingRun ϑ₂ := (WTAh.isAcceptingRun_iff A' ϑ₂).mpr
    ⟨isValidRun_homRun _ _ _ _ ρ_b hvb,
      (WTAh.avoidsZeroDivisors_iff A').mp hzd' ϑ₂ (isValidRun_homRun _ _ _ _ ρ_b hvb), by
      rw [target_homRun, homImageWTAh_final]
      exact Finset.mem_image_of_mem some (Finset.mem_singleton_self ())⟩
  have hy : ϑ₁.yield = ϑ₂.yield := by
    rw [yield_homRun, yield_homRun]
    have hy_a : ρ_a.yield = leaf .a rfl := yield_mk_zero rHatA .a rfl rfl _
    have hy_ga : ρ_ga.yield = unary .g (leaf .a rfl) := by
      dsimp only [ρ_ga]
      rw [yield_mk_unary rHatG .g () rfl rfl _
        (by rw [hposG]; exact Finset.mem_singleton_self _), hy_a]
    have hy_b : ρ_b.yield = leaf .b rfl := yield_mk_zero rHatB .b rfl rfl _
    rw [hy_ga, hy_b, hHatTetris_eval_g, hHatTetris_eval_a, hHatTetris_eval_b]
  have heq := (WTAh.isUnambiguous_iff A').mp hunamb ϑ₁.yield ϑ₁ ϑ₂ hacc₁ hacc₂ rfl hy.symm
  have hrr := congrArg (fun ϑ : PreRun rkDeltaTetris (Option Unit) ↦ ϑ.rootRule.lhs.posVar) heq
  have h1 : ϑ₁.rootRule = homRuleOfSym hHatTetris isNonerasing_hHatTetris .g
      (Rule.wtaChildState (Rule.isDepthOne_mkWTA SigmaTetris.g (fun _ ↦ ()) ())
        (mkWTA_lhs_eq SigmaTetris.g (fun _ ↦ ()) ())) () := by
    have ha := congrArg PreRun.rootRule (homRun_eq_mk_child A_hat isWTA_A_hat hHatTetris
      isNonerasing_hHatTetris hvga)
    exact ha.trans (homRunRule_eq hHatTetris isNonerasing_hHatTetris
      (Rule.isDepthOne_mkWTA SigmaTetris.g (fun _ ↦ ()) ())
      (mkWTA_lhs_eq SigmaTetris.g (fun _ ↦ ()) ()))
  have h2 : ϑ₂.rootRule = homRuleOfSym hHatTetris isNonerasing_hHatTetris .b
      (Rule.wtaChildState (Rule.isDepthOne_mkWTA (rk := rkSigmaTetris) SigmaTetris.b Fin.elim0 ())
        (mkWTA_lhs_eq (rk := rkSigmaTetris) SigmaTetris.b Fin.elim0 ())) () := by
    have hb := congrArg PreRun.rootRule (homRun_eq_mk_child A_hat isWTA_A_hat hHatTetris
      isNonerasing_hHatTetris hvb)
    exact hb.trans (homRunRule_eq hHatTetris isNonerasing_hHatTetris
      (Rule.isDepthOne_mkWTA (rk := rkSigmaTetris) SigmaTetris.b Fin.elim0 ())
      (mkWTA_lhs_eq (rk := rkSigmaTetris) SigmaTetris.b Fin.elim0 ()))
  rw [h1, h2, posVar_homRuleOfSym, posVar_homRuleOfSym] at hrr
  have hmem : [0] ∈ (hHatTetris.mapSym .g).posVar := by
    dsimp only [hHatTetris, binary]
    rw [RankedTree.posVar_node]
    exact Finset.mem_biUnion.mpr ⟨⟨0, by decide⟩, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨[], Finset.mem_singleton_self [], rfl⟩⟩
  rw [hrr] at hmem
  dsimp only [hHatTetris, binary, leaf] at hmem
  rw [RankedTree.posVar_node] at hmem
  obtain ⟨⟨n, hn⟩, _, hmem'⟩ := Finset.mem_biUnion.mp hmem
  obtain ⟨q, hq, _⟩ := Finset.mem_image.mp hmem'
  rcases n with _ | _ | n
  · simp only [↓reduceIte, RankedTree.posVar_node, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.mem_image] at hq
    obtain ⟨a, _⟩ := hq; exact Fin.elim0 a
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, RankedTree.posVar_node, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Finset.mem_image] at hq
    obtain ⟨a, _⟩ := hq; exact Fin.elim0 a
  · simp only [rkDeltaTetris] at hn; omega

end

end Papers.arxiv_2309_02761
