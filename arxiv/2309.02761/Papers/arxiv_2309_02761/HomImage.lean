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

public import Papers.arxiv_2309_02761.WTAh
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.Lex

/-!
# Eq-Restricted `WTAh` for Homomorphic Images and the Run Mapping `h^R`

This file formalizes:
* The eq-restricted `WTAh` construction `homImageWTAh` recognizing `h_⟦A⟧` for a classical `WTA` `A`
  and a nonerasing, nondeleting tree homomorphism `h` (Lemma `lm:WTAh for hom image`,
  `main.tex:483-514`).
* The run mapping `homRun` (`h^R`, Definition `def:hR on runs`, `main.tex:521-537`), its fiber-sum
  weight identity `runWeight_homImageWTAh_eq_sum_fiber`, and preservation of zero-divisor avoidance
  over nontrivial zero-sum free commutative semirings.

## Main definitions

* `Papers.arxiv_2309_02761.firstPosOfVar`
* `Papers.arxiv_2309_02761.homRunRule`
* `Papers.arxiv_2309_02761.homImageWTAh`
* `Papers.arxiv_2309_02761.homRun`

## Main results

* `Papers.arxiv_2309_02761.isEqRestricted_homImageWTAh`
* `Papers.arxiv_2309_02761.series_homImageWTAh` (Lemma `lm:WTAh for hom image`)
* `Papers.arxiv_2309_02761.exists_acceptingRun_homRun_eq`
* `Papers.arxiv_2309_02761.avoidsZeroDivisors_homImageWTAh`
-/

public section

namespace Papers.arxiv_2309_02761

universe u v w z

section TreeHelpers

variable {Γ : Type u} {rk : Γ → ℕ} {Z : Type*} {Z' : Type*}

private theorem mem_posVar_iff_exists_varAt (u : RankedTree rk Z) (p : Pos) :
    p ∈ u.posVar ↔ ∃ z : Z, u.varAt p = some z := by
  rw [RankedTree.mem_posVar_iff_isSome_varAt, Option.isSome_iff_exists]

private theorem isVar_substAtVars_var :
    ∀ (u : RankedTree rk Z) (f : Pos → Z'),
      (u.substAtVars fun p ↦ .var (f p)).isVar = u.isVar
  | .var _, _ => rfl
  | .node _ _, _ => rfl

private theorem posVar_substAtVars_var :
    ∀ (u : RankedTree rk Z) (f : Pos → Z'),
      (u.substAtVars fun p ↦ .var (f p)).posVar = u.posVar
  | .var _, _ => rfl
  | .node σ ch, f => by
    simp only [RankedTree.substAtVars_node, RankedTree.posVar_node]
    congr 1
    funext i
    rw [posVar_substAtVars_var (ch i) (fun p ↦ f (i.val :: p))]

private theorem varAt_substAtVars_var :
    ∀ (u : RankedTree rk Z) (f : Pos → Z') (p : Pos),
      (u.substAtVars fun q ↦ .var (f q)).varAt p = if p ∈ u.posVar then some (f p) else none
  | .var _, f, [] => by simp
  | .var _, _, _ :: _ => by simp [RankedTree.varAt]
  | .node _ _, _, [] => by simp
  | .node σ ch, f, a :: p => by
    simp only [RankedTree.substAtVars_node, RankedTree.varAt_node_cons,
      RankedTree.cons_mem_posVar_node_iff]
    by_cases ha : a < rk σ
    · simp only [ha, ↓reduceDIte, exists_true_left]
      exact varAt_substAtVars_var (ch ⟨a, ha⟩) (fun q ↦ f (a :: q)) p
    · simp [ha]

private theorem matches_substAtVars_var_iff :
    ∀ (u : RankedTree rk Z) (f : Pos → Z') (t : GroundTree rk),
      (u.substAtVars fun q ↦ .var (f q)).Matches t ↔ u.Matches t
  | .var _, _, _ => Iff.rfl
  | .node _ _, _, .var e => Empty.elim e
  | .node σ ch, f, .node τ ch' => by
    simp only [RankedTree.substAtVars_node, RankedTree.Matches]
    constructor <;> rintro ⟨h, hch⟩ <;> subst h <;> refine ⟨rfl, fun i ↦ ?_⟩
    · exact (matches_substAtVars_var_iff (ch i) _ (ch' i)).mp (hch i)
    · exact (matches_substAtVars_var_iff (ch i) _ (ch' i)).mpr (hch i)

private theorem substAtVars_var_congr :
    ∀ {u : RankedTree rk Z} {f g : Pos → Z'},
      (∀ p ∈ u.posVar, f p = g p) →
      (u.substAtVars fun p ↦ .var (f p)) = u.substAtVars fun p ↦ .var (g p)
  | .var _, _, _, h => by simp [h [] (by simp)]
  | .node σ ch, _, _, h => by
    simp only [RankedTree.substAtVars_node]
    congr 1
    funext i
    exact substAtVars_var_congr fun p hp ↦
      h (i.val :: p) ((RankedTree.cons_mem_posVar_node_iff σ ch i.val p).mpr ⟨i.isLt, hp⟩)

private theorem substAtVars_mapVar_var {Z₁ : Type*} {Z₂ : Type*} :
    ∀ (u : RankedTree rk Z₁) (e : Z₁ → Z₂) (f : Pos → Z'),
      ((u.mapVar e).substAtVars fun p ↦ .var (f p)) = u.substAtVars fun p ↦ .var (f p)
  | .var _, _, _ => rfl
  | .node σ ch, e, f => by
    simp only [RankedTree.mapVar_node, RankedTree.substAtVars_node]
    congr 1
    funext i
    exact substAtVars_mapVar_var (ch i) e (fun p ↦ f (i.val :: p))

/-- Computable leftmost (hence lexicographically minimal) position of variable `z` in `u`. -/
@[expose]
def firstPosOfVar [DecidableEq Z] : RankedTree rk Z → Z → Option Pos
  | .var z', z => if z' = z then some [] else none
  | .node σ ch, z =>
    (List.finRange (rk σ)).findSome? fun i ↦ (firstPosOfVar (ch i) z).map (List.cons i.val)

theorem firstPosOfVar_isSome_iff [DecidableEq Z] :
    ∀ (u : RankedTree rk Z) (z : Z), (firstPosOfVar u z).isSome ↔ z ∈ u.varSet
  | .var z', z => by
    simp only [firstPosOfVar, RankedTree.varSet_var, Finset.mem_singleton]
    by_cases h : z' = z
    · simp [h]
    · simp [h, Ne.symm h]
  | .node σ ch, z => by
    simp only [firstPosOfVar, RankedTree.varSet_node, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · intro h
      rw [Option.isSome_iff_exists] at h
      obtain ⟨p, hp⟩ := h
      rw [List.findSome?_eq_some_iff] at hp
      obtain ⟨l₁, i, l₂, _, hmap, _⟩ := hp
      rw [Option.map_eq_some_iff] at hmap
      obtain ⟨p', hp', _⟩ := hmap
      exact ⟨i, (firstPosOfVar_isSome_iff (ch i) z).mp (by simp [hp'])⟩
    · rintro ⟨i, hi⟩
      have hsi := (firstPosOfVar_isSome_iff (ch i) z).mpr hi
      rw [Option.isSome_iff_exists] at hsi ⊢
      obtain ⟨p', hp'⟩ := hsi
      cases hres : (List.finRange (rk σ)).findSome?
          (fun k ↦ (firstPosOfVar (ch k) z).map (List.cons k.val)) with
      | some p => exact ⟨p, rfl⟩
      | none =>
        rw [List.findSome?_eq_none_iff] at hres
        have hnone := hres i (List.mem_finRange i)
        simp [hp'] at hnone

theorem firstPosOfVar_eq_some_iff [DecidableEq Z] :
    ∀ (u : RankedTree rk Z) (z : Z) (p : Pos),
      firstPosOfVar u z = some p →
        p ∈ u.posVar ∧ u.varAt p = some z ∧ ∀ q ∈ u.posOfVar z, p ≤ q
  | .var z', z, p, h => by
    simp only [firstPosOfVar] at h
    split_ifs at h with hz
    · subst hz
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨Finset.mem_singleton_self [], rfl, fun q hq ↦ ?_⟩
      have hq' : q = [] := Finset.mem_singleton.mp (Finset.mem_filter.mp hq).1
      subst hq'
      exact le_rfl
  | .node σ ch, z, p, h => by
    simp only [firstPosOfVar] at h
    have aux_pw : ∀ (l : List (Fin (rk σ))), l.Pairwise (· < ·) → ∀ p : Pos,
        (l.findSome? fun i ↦ (firstPosOfVar (ch i) z).map (List.cons i.val)) = some p →
        ∃ i ∈ l, ∃ p', firstPosOfVar (ch i) z = some p' ∧ p = i.val :: p' ∧
          ∀ j ∈ l, j < i → firstPosOfVar (ch j) z = none := by
      intro l hpw
      induction l with
      | nil => intro p hp; simp at hp
      | cons a rest ih =>
        obtain ⟨ha_lt, hpw_rest⟩ := List.pairwise_cons.mp hpw
        intro p hp
        simp only [List.findSome?_cons] at hp
        cases hf : firstPosOfVar (ch a) z with
        | some p' =>
          simp only [hf, Option.map_some, Option.some.injEq] at hp
          refine ⟨a, List.mem_cons_self, p', hf, hp.symm, fun j hj hlt ↦ ?_⟩
          rcases List.mem_cons.mp hj with rfl | hj'
          · exact absurd hlt (lt_irrefl _)
          · exact absurd (lt_trans (ha_lt j hj') hlt) (lt_irrefl _)
        | none =>
          simp only [hf, Option.map_none] at hp
          obtain ⟨i, hi, p', hfp, rfl, hprev⟩ := ih hpw_rest p hp
          refine ⟨i, List.mem_cons_of_mem a hi, p', hfp, rfl, fun j hj hlt ↦ ?_⟩
          rcases List.mem_cons.mp hj with rfl | hj'
          · exact hf
          · exact hprev j hj' hlt
    have hpw : (List.finRange (rk σ)).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      simpa using hab
    obtain ⟨i, _, p', hfp, rfl, hprev⟩ := aux_pw (List.finRange (rk σ)) hpw p h
    obtain ⟨hp', hv', hmin'⟩ := firstPosOfVar_eq_some_iff (ch i) z p' hfp
    refine ⟨(RankedTree.cons_mem_posVar_node_iff σ ch i.val p').mpr ⟨i.isLt, hp'⟩,
      by simp [i.isLt, hv'], fun q hq ↦ ?_⟩
    obtain ⟨hq_pos, hq_var⟩ := Finset.mem_filter.mp hq
    cases q with
    | nil => simp at hq_pos
    | cons b q' =>
      obtain ⟨hb, hq'⟩ := (RankedTree.cons_mem_posVar_node_iff σ ch b q').mp hq_pos
      simp only [RankedTree.varAt_node_cons, hb, ↓reduceDIte] at hq_var
      let j : Fin (rk σ) := ⟨b, hb⟩
      have hj_ne : firstPosOfVar (ch j) z ≠ none := by
        have hmem_var : z ∈ (ch j).varSet :=
          (RankedTree.mem_varSet_iff_exists_varAt (ch j) z).mpr ⟨q', hq', hq_var⟩
        have hsi := (firstPosOfVar_isSome_iff (ch j) z).mpr hmem_var
        intro hnone
        simp [hnone] at hsi
      rcases lt_trichotomy i.val b with hlt | rfl | hgt
      · exact le_of_lt (List.Lex.rel hlt)
      · exact List.cons_le_cons i.val (hmin' q' (Finset.mem_filter.mpr ⟨hq', hq_var⟩))
      · exact absurd (hprev j (List.mem_finRange j) hgt) hj_ne

theorem firstPosOfVar_mapVar_of_injective [DecidableEq Z] [DecidableEq Z']
    {e : Z → Z'} (he : Function.Injective e) :
    ∀ (u : RankedTree rk Z) (z : Z), firstPosOfVar (u.mapVar e) (e z) = firstPosOfVar u z
  | .var z', z => by
    simp only [RankedTree.mapVar_var, firstPosOfVar, he.eq_iff]
  | .node σ ch, z => by
    simp only [RankedTree.mapVar_node, firstPosOfVar]
    congr 1
    funext i
    rw [firstPosOfVar_mapVar_of_injective he (ch i) z]

/-- Access the child subrun of a pre-run at variable position `p ∈ ρ.rootRule.lhs.posVar`. -/
@[expose]
def PreRun.child {Q : Type*} :
    (ρ : PreRun rk Q) → (p : Pos) → p ∈ ρ.rootRule.lhs.posVar → PreRun rk Q
  | .mk _ sub, p, hp => sub p hp

theorem PreRun.child_eq_of_eq {Q : Type*} {ρ₁ ρ₂ : PreRun rk Q} (heq : ρ₁ = ρ₂)
    (p : Pos) (hp₁ : p ∈ ρ₁.rootRule.lhs.posVar) (hp₂ : p ∈ ρ₂.rootRule.lhs.posVar) :
    ρ₁.child p hp₁ = ρ₂.child p hp₂ := by
  subst heq
  rfl

end TreeHelpers

section HomImageWTAh

variable {S : Type w} [CommSemiring S]
variable {Γ : Type u} {Δ : Type v} {rk₁ : Γ → ℕ} {rk₂ : Δ → ℕ} {Q : Type z}

/-- Extract the child state `q_i` from a depth-one (`WTA`) rule whose LHS is `.node σ ch`. -/
@[expose]
def Rule.wtaChildState {r : Rule rk₁ Q} (hd : r.IsDepthOne)
    {σ : Γ} {ch : Fin (rk₁ σ) → RankedTree rk₁ Q} (hl : r.lhs = .node σ ch)
    (i : Fin (rk₁ σ)) : Q :=
  match hc : ch i with
  | .var q => q
  | .node _ _ =>
    False.elim (by
      obtain ⟨σ', qs', hlw⟩ := (Rule.isDepthOne_iff r).mp hd
      have heq := hl.symm.trans hlw
      have hσ : σ = σ' := by injection heq
      subst hσ
      have hch : ch = fun j ↦ RankedTree.var (qs' j) := by injection heq
      have hi := congrFun hch i
      rw [hc] at hi
      cases hi)

theorem Rule.lhs_eq_mkWTA_of_isDepthOne {r : Rule rk₁ Q} (hd : r.IsDepthOne)
    {σ : Γ} {ch : Fin (rk₁ σ) → RankedTree rk₁ Q} (hl : r.lhs = .node σ ch) :
    r.lhs = RankedTree.node σ fun i ↦ RankedTree.var (Rule.wtaChildState hd hl i) := by
  rw [hl]
  congr 1
  funext i
  unfold Rule.wtaChildState
  split
  · rename_i q hq; exact hq
  · exact False.elim (by
      rename_i σ' ch' hc
      obtain ⟨σ₀, qs₀, hlw⟩ := (Rule.isDepthOne_iff r).mp hd
      have heq := hl.symm.trans hlw
      have hσ : σ = σ₀ := by injection heq
      subst hσ
      have hch : ch = fun j ↦ RankedTree.var (qs₀ j) := by injection heq
      have hi := congrFun hch i
      rw [hc] at hi
      cases hi)

theorem Rule.eq_mkWTA_of_isWTA {r : Rule rk₁ Q} (hlin : r.IsLinear) (hd : r.IsDepthOne)
    {σ : Γ} {ch : Fin (rk₁ σ) → RankedTree rk₁ Q} (hl : r.lhs = .node σ ch) :
    r = Rule.mkWTA σ (Rule.wtaChildState hd hl) r.target := by
  have hlhs := Rule.lhs_eq_mkWTA_of_isDepthOne hd hl
  refine Rule.ext hlhs rfl ?_
  ext ⟨p₁, p₂⟩
  rw [Rule.mkWTA_equiv, Rule.mem_diagEquiv_iff]
  constructor
  · intro hp
    have h12 : p₁ = p₂ := (Rule.isLinear_iff r).mp hlin (p₁, p₂) hp
    subst h12
    exact ⟨hlhs ▸ (r.equiv_mem (p₁, p₁) hp).1, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact r.equiv_refl p₁ (hlhs.symm ▸ hp)

/-- State assigned to position `p` in `u⟦q_1, ..., q_k⟧`: `some (qs i)` at the lex-minimal
occurrence of `i` in `u` and `none` (`⊥`) elsewhere. -/
@[expose]
def homLhsState {k : ℕ} (u : RankedTree rk₂ (Fin k)) (qs : Fin k → Q) (p : Pos) : Option Q :=
  match u.varAt p with
  | some i => if firstPosOfVar u i = some p then some (qs i) else none
  | none => none

/-- Left-hand side `u⟦q_1, ..., q_k⟧` obtained by placing `some (qs i)` at the lex-minimal
occurrence of `i` in `u` and `none` (`⊥`) at all other occurrences (Lemma `lm:WTAh for hom image`,
`main.tex:501-504`). -/
@[expose]
def homLhs {k : ℕ} (u : RankedTree rk₂ (Fin k)) (qs : Fin k → Q) : RankedTree rk₂ (Option Q) :=
  u.substAtVars fun p ↦ .var (homLhsState u qs p)

theorem posVar_homLhs {k : ℕ} (u : RankedTree rk₂ (Fin k)) (qs : Fin k → Q) :
    (homLhs u qs).posVar = u.posVar :=
  posVar_substAtVars_var u (homLhsState u qs)

theorem varAt_homLhs {k : ℕ} (u : RankedTree rk₂ (Fin k)) (qs : Fin k → Q) (p : Pos) :
    (homLhs u qs).varAt p =
      match u.varAt p with
      | some i => some (if firstPosOfVar u i = some p then some (qs i) else none)
      | none => none := by
  rw [homLhs, varAt_substAtVars_var]
  by_cases hp : p ∈ u.posVar
  · simp only [hp, ↓reduceIte, homLhsState]
    cases hv : u.varAt p with
    | none =>
      exfalso
      obtain ⟨i, hi⟩ := (mem_posVar_iff_exists_varAt u p).mp hp
      rw [hv] at hi
      cases hi
    | some i => rfl
  · simp only [hp, ↓reduceIte]
    cases hv : u.varAt p with
    | none => rfl
    | some i =>
      exfalso
      exact hp ((mem_posVar_iff_exists_varAt u p).mpr ⟨i, hv⟩)

theorem matches_homLhs_iff {k : ℕ} (u : RankedTree rk₂ (Fin k)) (qs : Fin k → Q)
    (t : GroundTree rk₂) :
    (homLhs u qs).Matches t ↔ u.Matches t :=
  matches_substAtVars_var_iff u (homLhsState u qs) t

/-- Equivalence relation `E = ⋃_{i} pos_{x_i}(u)^2` equating positions of the same variable
(`main.tex:499-500`). -/
@[expose]
def homEquiv {k : ℕ} (u : RankedTree rk₂ (Fin k)) : Finset (Pos × Pos) :=
  (u.posVar ×ˢ u.posVar).filter fun pair ↦ u.varAt pair.1 = u.varAt pair.2

/-- Homomorphic image `h^R(r)` of a depth-one rule `σ(q_1, ..., q_k) → q`
(Definition `def:hR on runs`, `main.tex:521-525`). -/
@[expose]
def homRuleOfSym (h : TreeHom rk₁ rk₂) (hne : h.IsNonerasing)
    (σ : Γ) (qs : Fin (rk₁ σ) → Q) (q : Q) : Rule rk₂ (Option Q) where
  lhs := homLhs (h.mapSym σ) qs
  lhs_not_var := by
    rw [homLhs, isVar_substAtVars_var]
    exact (TreeHom.isNonerasing_iff h).mp hne σ
  target := some q
  equiv := homEquiv (h.mapSym σ)
  equiv_mem := by
    intro pair hp
    rw [posVar_homLhs]
    exact Finset.mem_product.mp (Finset.mem_filter.mp hp).1
  equiv_refl := by
    intro p hp
    rw [posVar_homLhs] at hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hp⟩, rfl⟩
  equiv_symm := by
    intro p₁ p₂ hp
    obtain ⟨hprod, hv⟩ := Finset.mem_filter.mp hp
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hprod
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h₂, h₁⟩, hv.symm⟩
  equiv_trans := by
    intro p₁ p₂ p₃ h12 h23
    obtain ⟨hp12, hv12⟩ := Finset.mem_filter.mp h12
    obtain ⟨hp23, hv23⟩ := Finset.mem_filter.mp h23
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(Finset.mem_product.mp hp12).1, (Finset.mem_product.mp hp23).2⟩, hv12.trans hv23⟩

theorem posVar_homRuleOfSym (h : TreeHom rk₁ rk₂) (hne : h.IsNonerasing)
    (σ : Γ) (qs : Fin (rk₁ σ) → Q) (q : Q) :
    (homRuleOfSym h hne σ qs q).lhs.posVar = (h.mapSym σ).posVar :=
  posVar_homLhs (h.mapSym σ) qs

/-- Homomorphic image `h^R(r)` of a depth-one rule `r` of a WTA (Definition `def:hR on runs`,
`main.tex:521-525`). -/
@[expose]
def homRunRule (h : TreeHom rk₁ rk₂) (hne : h.IsNonerasing)
    (r : Rule rk₁ Q) (hd : r.IsDepthOne) : Rule rk₂ (Option Q) :=
  match hl : r.lhs with
  | .var _ =>
    (by have hv := r.lhs_not_var; rw [hl, RankedTree.isVar_var] at hv; cases hv)
  | .node σ _ =>
    homRuleOfSym h hne σ (Rule.wtaChildState hd hl) r.target

theorem homRunRule_eq (h : TreeHom rk₁ rk₂) (hne : h.IsNonerasing)
    {r : Rule rk₁ Q} (hd : r.IsDepthOne)
    {σ : Γ} {ch : Fin (rk₁ σ) → RankedTree rk₁ Q} (hl : r.lhs = .node σ ch) :
    homRunRule h hne r hd = homRuleOfSym h hne σ (Rule.wtaChildState hd hl) r.target := by
  unfold homRunRule
  split
  · rename_i z hz; rw [hl] at hz; cases hz
  · rename_i σ' ch' hl'
    have hσ : σ = σ' := by injection (hl.symm.trans hl')
    subst hσ
    have hch : ch = ch' := by injection (hl.symm.trans hl')
    subst hch
    rfl

theorem homRunRule_target (h : TreeHom rk₁ rk₂) (hne : h.IsNonerasing)
    (r : Rule rk₁ Q) (hd : r.IsDepthOne) :
    (homRunRule h hne r hd).target = some r.target := by
  cases hl : r.lhs with
  | var _ => have hv := r.lhs_not_var; rw [hl, RankedTree.isVar_var] at hv; cases hv
  | node σ ch => rw [homRunRule_eq h hne hd hl]; rfl

theorem homRuleOfSym_eq_of_mapSymNat_eq {h : TreeHom rk₁ rk₂} {hne : h.IsNonerasing}
    {σ₁ σ₂ : Γ} {qs₁ : Fin (rk₁ σ₁) → Q} {qs₂ : Fin (rk₁ σ₂) → Q} {q : Q}
    (hrk : rk₁ σ₁ = rk₁ σ₂) (hmap : h.mapSymNat σ₁ = h.mapSymNat σ₂)
    (hqs : ∀ i : Fin (rk₁ σ₁), qs₁ i = qs₂ (Fin.cast hrk i)) :
    homRuleOfSym h hne σ₁ qs₁ q = homRuleOfSym h hne σ₂ qs₂ q := by
  have hm := TreeHom.mapSym_eq_of_mapSymNat_eq hrk hmap
  have hcast_inj : Function.Injective (Fin.cast hrk.symm) := (Fin.castOrderIso hrk.symm).injective
  have hlhs : homLhs (h.mapSym σ₁) qs₁ = homLhs (h.mapSym σ₂) qs₂ := by
    rw [homLhs, homLhs, hm, substAtVars_mapVar_var]
    refine substAtVars_var_congr fun p hp ↦ ?_
    obtain ⟨j, hj⟩ := (mem_posVar_iff_exists_varAt (h.mapSym σ₂) p).mp hp
    simp only [homLhsState, RankedTree.varAt_mapVar, hj, Option.map_some]
    have hfp := firstPosOfVar_mapVar_of_injective hcast_inj (h.mapSym σ₂) j
    rw [hfp]
    have hqeq : qs₁ (Fin.cast hrk.symm j) = qs₂ j := by
      simpa using hqs (Fin.cast hrk.symm j)
    rw [hqeq]
  refine Rule.ext hlhs rfl ?_
  ext ⟨p₁, p₂⟩
  simp only [homRuleOfSym, homEquiv, Finset.mem_filter, Finset.mem_product, hm,
    RankedTree.posVar_mapVar, RankedTree.varAt_mapVar]
  constructor <;> rintro ⟨hmem, hv⟩ <;> refine ⟨hmem, ?_⟩
  · cases h1 : (h.mapSym σ₂).varAt p₁ with
    | none =>
      cases h2 : (h.mapSym σ₂).varAt p₂ with
      | none => rfl
      | some j₂ => simp [h1, h2] at hv
    | some j₁ =>
      cases h2 : (h.mapSym σ₂).varAt p₂ with
      | none => simp [h1, h2] at hv
      | some j₂ =>
        simp only [h1, h2, Option.map_some, Option.some.injEq] at hv
        exact congrArg some (hcast_inj hv)
  · rw [hv]

/-- The eq-restricted `WTAh` `A'` over `Option Q` (`none` = sink `⊥`, `some q` = original state)
recognizing the homomorphic image `h_⟦A⟧` of a classical `WTA` `A` (Lemma `lm:WTAh for hom image`,
`main.tex:483-514`). -/
def homImageWTAh [Fintype Δ] [DecidableEq Δ] [DecidableEq Q]
    (A : WTAh S rk₁ Q) (hWTA : A.IsWTA)
    (h : TreeHom rk₁ rk₂) (hne : h.IsNonerasing) : WTAh S rk₂ (Option Q) where
  final := A.final.image some
  rules :=
    (A.rules.attach.image fun x ↦
      homRunRule h hne x.1 ((WTAh.isWTA_iff A).mp hWTA x.1 x.2).2) ∪
    Finset.univ.image fun δ : Δ ↦ Rule.mkWTA δ (fun _ ↦ none) none
  wt := fun r' ↦
    match r'.target with
    | none => 1
    | some _ =>
      ∑ x ∈ A.rules.attach.filter (fun x ↦
        homRunRule h hne x.1 ((WTAh.isWTA_iff A).mp hWTA x.1 x.2).2 = r'), A.wt x.1

theorem homImageWTAh_final [Fintype Δ] [DecidableEq Δ] [DecidableEq Q]
    (A : WTAh S rk₁ Q) (hWTA : A.IsWTA)
    (h : TreeHom rk₁ rk₂) (hne : h.IsNonerasing) :
    (homImageWTAh A hWTA h hne).final = A.final.image some := by
  unfold homImageWTAh; rfl

theorem isEqRestricted_homImageWTAh [Fintype Δ] [DecidableEq Δ] [DecidableEq Q]
    (A : WTAh S rk₁ Q) (hWTA : A.IsWTA)
    (h : TreeHom rk₁ rk₂) (hne : h.IsNonerasing) :
    (homImageWTAh A hWTA h hne).IsEqRestricted none where
  bot_not_final := by simp [homImageWTAh]
  sink_rule_mem := fun δ ↦ by
    simp only [homImageWTAh, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr ⟨δ, rfl⟩
  sink_rule_wt := fun _ ↦ rfl
  target_bot_only_sink := fun r' hr' htg ↦ by
    simp only [homImageWTAh, Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and,
      Finset.mem_univ, Subtype.exists] at hr'
    rcases hr' with ⟨r, hr, rfl⟩ | ⟨δ, rfl⟩
    · rw [homRunRule_target] at htg
      cases htg
    · exact ⟨δ, rfl⟩
  unique_non_sink := fun r' hr' htg p₁ hp₁ ↦ by
    simp only [homImageWTAh, Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and,
      Finset.mem_univ, Subtype.exists] at hr'
    rcases hr' with ⟨r, hr, rfl⟩ | ⟨δ, rfl⟩
    · have hd := ((WTAh.isWTA_iff A).mp hWTA r hr).2
      cases hl : r.lhs with
      | var _ => have hv := r.lhs_not_var; rw [hl, RankedTree.isVar_var] at hv; cases hv
      | node σ ch =>
        rw [homRunRule_eq h hne hd hl] at hp₁ ⊢
        simp only [homRuleOfSym, posVar_homLhs] at hp₁
        obtain ⟨i, hi⟩ := (mem_posVar_iff_exists_varAt (h.mapSym σ) p₁).mp hp₁
        have hmem_var : i ∈ (h.mapSym σ).varSet :=
          (RankedTree.mem_varSet_iff_exists_varAt _ _).mpr ⟨p₁, hp₁, hi⟩
        obtain ⟨p₀, hp₀⟩ := Option.isSome_iff_exists.mp
          ((firstPosOfVar_isSome_iff (h.mapSym σ) i).mpr hmem_var)
        obtain ⟨hp₀_pos, hp₀_var, _⟩ := firstPosOfVar_eq_some_iff (h.mapSym σ) i p₀ hp₀
        refine ⟨p₀, ⟨?_, ?_⟩, ?_⟩
        · rw [Rule.mem_equivClass_iff]
          refine ⟨by simp [homRuleOfSym, posVar_homLhs, hp₀_pos], ?_⟩
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hp₁, hp₀_pos⟩, hi.trans hp₀_var.symm⟩
        · simp [homRuleOfSym, varAt_homLhs, hp₀_var, hp₀]
        · rintro p₂ ⟨hrel, hne₂⟩
          rw [Rule.mem_equivClass_iff] at hrel
          obtain ⟨hprod, hveq⟩ := Finset.mem_filter.mp hrel.2
          have hi₂ : (h.mapSym σ).varAt p₂ = some i := hveq.symm.trans hi
          simp only [homRuleOfSym, varAt_homLhs, hi₂] at hne₂
          split_ifs at hne₂ with h2
          · exact Option.some.inj (h2.symm.trans hp₀)
          · exact (hne₂ rfl).elim
    · exact (htg rfl).elim

/-- The run mapping `h^R` sending every valid run `ρ` of a `WTA` `A` to a valid run of
`homImageWTAh A hWTA h hne` (Definition `def:hR on runs`, `main.tex:527-537`). -/
@[expose]
def homRun [Fintype Δ] [DecidableEq Γ] [DecidableEq Δ] [DecidableEq Q]
    (A : WTAh S rk₁ Q) (hWTA : A.IsWTA)
    (h : TreeHom rk₁ rk₂) (hne : h.IsNonerasing) :
    (ρ : PreRun rk₁ Q) → PreRun.IsValidRun A.rules ρ → PreRun rk₂ (Option Q)
  | .mk r sub, hval =>
    have hmk := (PreRun.isValidRun_mk A.rules r sub).mp hval
    have hr : r ∈ A.rules := hmk.1
    have hd : r.IsDepthOne := ((WTAh.isWTA_iff A).mp hWTA r hr).2
    .mk (homRunRule h hne r hd) fun p hp ↦
      match hl : r.lhs with
      | .var _ =>
        False.elim (by have hv := r.lhs_not_var; rw [hl, RankedTree.isVar_var] at hv; cases hv)
      | .node σ _ =>
        have hp' : p ∈ (h.mapSym σ).posVar := by
          rw [homRunRule_eq h hne hd hl] at hp
          simpa [homRuleOfSym, posVar_homLhs] using hp
        match hv : (h.mapSym σ).varAt p with
        | none =>
          False.elim (by
            obtain ⟨i, hi⟩ := (mem_posVar_iff_exists_varAt (h.mapSym σ) p).mp hp'
            rw [hv] at hi; cases hi)
        | some i =>
          have hi_pos : [i.val] ∈ r.lhs.posVar := by
            rw [Rule.lhs_eq_mkWTA_of_isDepthOne hd hl]
            exact (RankedTree.cons_mem_posVar_node_iff σ _ i.val []).mpr ⟨i.isLt, by simp⟩
          if firstPosOfVar (h.mapSym σ) i = some p then
            homRun A hWTA h hne (sub [i.val] hi_pos) (hmk.2.2.2 [i.val] hi_pos)
          else
            WTAh.sinkRun none (h.eval (sub [i.val] hi_pos).yield)

theorem rootRule_homRun [Fintype Δ] [DecidableEq Γ] [DecidableEq Δ] [DecidableEq Q]
    (A : WTAh S rk₁ Q) (hWTA : A.IsWTA)
    (h : TreeHom rk₁ rk₂) (hne : h.IsNonerasing)
    {r : Rule rk₁ Q} {sub : (p : Pos) → p ∈ r.lhs.posVar → PreRun rk₁ Q}
    (hval : PreRun.IsValidRun A.rules (.mk r sub)) :
    (homRun A hWTA h hne (.mk r sub) hval).rootRule =
      homRunRule h hne r ((WTAh.isWTA_iff A).mp hWTA r
        ((PreRun.isValidRun_mk A.rules r sub).mp hval).1).2 := by
  rw [homRun]
  rfl

theorem target_homRun [Fintype Δ] [DecidableEq Γ] [DecidableEq Δ] [DecidableEq Q]
    (A : WTAh S rk₁ Q) (hWTA : A.IsWTA)
    (h : TreeHom rk₁ rk₂) (hne : h.IsNonerasing)
    (ρ : PreRun rk₁ Q) (hval : PreRun.IsValidRun A.rules ρ) :
    (homRun A hWTA h hne ρ hval).target = some ρ.target := by
  cases ρ with
  | mk r sub =>
    rw [homRun]
    exact homRunRule_target h hne r _

theorem child_homRun_mk [Fintype Δ] [DecidableEq Γ] [DecidableEq Δ] [DecidableEq Q]
    (A : WTAh S rk₁ Q) (hWTA : A.IsWTA)
    (h : TreeHom rk₁ rk₂) (hne : h.IsNonerasing)
    {r : Rule rk₁ Q} {sub : (p : Pos) → p ∈ r.lhs.posVar → PreRun rk₁ Q}
    (hval : PreRun.IsValidRun A.rules (.mk r sub))
    {σ : Γ} {ch : Fin (rk₁ σ) → RankedTree rk₁ Q} (hl : r.lhs = .node σ ch)
    {p : Pos} (hp : p ∈ (homRun A hWTA h hne (.mk r sub) hval).rootRule.lhs.posVar)
    {i : Fin (rk₁ σ)} (hi : (h.mapSym σ).varAt p = some i) :
    have hmk := (PreRun.isValidRun_mk A.rules r sub).mp hval
    have hd := ((WTAh.isWTA_iff A).mp hWTA r hmk.1).2
    have hi_pos : [i.val] ∈ r.lhs.posVar := by
      rw [Rule.lhs_eq_mkWTA_of_isDepthOne hd hl]
      exact (RankedTree.cons_mem_posVar_node_iff σ _ i.val []).mpr ⟨i.isLt, by simp⟩
    (homRun A hWTA h hne (.mk r sub) hval).child p hp =
      if firstPosOfVar (h.mapSym σ) i = some p then
        homRun A hWTA h hne (sub [i.val] hi_pos) (hmk.2.2.2 [i.val] hi_pos)
      else
        WTAh.sinkRun none (h.eval (sub [i.val] hi_pos).yield) := by
  revert hp
  rw [homRun]
  intro hp
  dsimp only [PreRun.child]
  split
  · rename_i z hz; rw [hl] at hz; cases hz
  · rename_i σ' ch' hl'
    have hσ : σ = σ' := by injection (hl.symm.trans hl')
    subst hσ
    have hch : ch = ch' := by injection (hl.symm.trans hl')
    subst hch
    split
    · rename_i hnone; rw [hi] at hnone; cases hnone
    · rename_i i' hi'
      have hii' : i = i' := Option.some.inj (hi.symm.trans hi')
      subst hii'
      rfl

private theorem preRun_eq_mk_child {Γ' : Type*} {rk' : Γ' → ℕ} {Q' : Type*}
    (ϑ : PreRun rk' Q') {r₀ : Rule rk' Q'} (hrt : ϑ.rootRule = r₀) :
    ϑ = PreRun.mk r₀ fun p hp ↦
      ϑ.child p ((congrArg (fun x : Rule rk' Q' ↦ x.lhs.posVar) hrt).symm ▸ hp) := by
  cases ϑ with
  | mk r' sub' =>
    rw [PreRun.rootRule_mk] at hrt
    subst hrt
    rfl

theorem homRun_eq_mk_child [Fintype Δ] [DecidableEq Γ] [DecidableEq Δ] [DecidableEq Q]
    (A : WTAh S rk₁ Q) (hWTA : A.IsWTA)
    (h : TreeHom rk₁ rk₂) (hne : h.IsNonerasing)
    {r : Rule rk₁ Q} {sub : (p : Pos) → p ∈ r.lhs.posVar → PreRun rk₁ Q}
    (hval : PreRun.IsValidRun A.rules (.mk r sub)) :
    have hmk := (PreRun.isValidRun_mk A.rules r sub).mp hval
    have hd := ((WTAh.isWTA_iff A).mp hWTA r hmk.1).2
    homRun A hWTA h hne (.mk r sub) hval =
      PreRun.mk (homRunRule h hne r hd) fun p hp ↦
        (homRun A hWTA h hne (.mk r sub) hval).child p
          ((congrArg (fun x : Rule rk₂ (Option Q) ↦ x.lhs.posVar)
            (rootRule_homRun A hWTA h hne hval)).symm ▸ hp) :=
  preRun_eq_mk_child (homRun A hWTA h hne (.mk r sub) hval) (rootRule_homRun A hWTA h hne hval)

theorem yield_mk_of_lhs_wta {r : Rule rk₁ Q}
    {sub : (p : Pos) → p ∈ r.lhs.posVar → PreRun rk₁ Q}
    {σ : Γ} {qs : Fin (rk₁ σ) → Q}
    (hlw : r.lhs = RankedTree.node σ fun i ↦ RankedTree.var (qs i)) :
    (PreRun.mk r sub).yield =
      RankedTree.node σ fun i ↦
        (sub [i.val] (by
          rw [hlw]
          exact (RankedTree.cons_mem_posVar_node_iff σ _ i.val []).mpr
            ⟨i.isLt, by simp⟩)).yield := by
  rw [PreRun.yield_mk]
  refine (RankedTree.substAtVarsDep_eq_iff_matches _ _ _).mpr ⟨?_, fun p hp ↦ ?_⟩
  · rw [hlw]; exact ⟨rfl, fun _ ↦ trivial⟩
  · have hp' : p ∈ (RankedTree.node σ fun i ↦ RankedTree.var (qs i)).posVar := hlw ▸ hp
    cases p with
    | nil => simp at hp'
    | cons a q' =>
      obtain ⟨ha, hq'⟩ := (RankedTree.cons_mem_posVar_node_iff σ _ a q').mp hp'
      have hq_nil : q' = [] := Finset.mem_singleton.mp hq'
      subst hq_nil
      simp only [RankedTree.subtree_node_cons, ha, ↓reduceDIte, RankedTree.subtree_nil]

theorem yield_homRun [Fintype Δ] [DecidableEq Γ] [DecidableEq Δ] [DecidableEq Q]
    (A : WTAh S rk₁ Q) (hWTA : A.IsWTA)
    (h : TreeHom rk₁ rk₂) (hne : h.IsNonerasing) :
    ∀ (ρ : PreRun rk₁ Q) (hval : PreRun.IsValidRun A.rules ρ),
      (homRun A hWTA h hne ρ hval).yield = h.eval ρ.yield
  | .mk r sub, hval => by
    have hmk := (PreRun.isValidRun_mk A.rules r sub).mp hval
    have hd : r.IsDepthOne := ((WTAh.isWTA_iff A).mp hWTA r hmk.1).2
    cases hl : r.lhs with
    | var _ => have hv := r.lhs_not_var; rw [hl, RankedTree.isVar_var] at hv; cases hv
    | node σ ch =>
      have hl_wta := Rule.lhs_eq_mkWTA_of_isDepthOne hd hl
      rw [yield_mk_of_lhs_wta hl_wta, TreeHom.eval_node]
      have hrr := homRunRule_eq h hne hd hl
      rw [homRun_eq_mk_child A hWTA h hne hval, PreRun.yield_mk]
      refine (RankedTree.substAtVarsDep_eq_iff_matches _ _ _).mpr ⟨?_, fun p hp ↦ ?_⟩
      · rw [hrr]
        simp only [homRuleOfSym, matches_homLhs_iff]
        rw [RankedTree.subst_eq_substAtVars (h.mapSym σ) _
          (fun p ↦ match (h.mapSym σ).varAt p with
            | some i => h.eval (sub [i.val] (by
                rw [hl_wta]
                exact (RankedTree.cons_mem_posVar_node_iff σ _ i.val []).mpr
                  ⟨i.isLt, by simp⟩)).yield
            | none => h.eval (PreRun.mk r sub).yield) (fun q _ i hvi ↦ by simp [hvi])]
        exact RankedTree.matches_substAtVars _ _
      · have hp' : p ∈ (h.mapSym σ).posVar := by
          rw [hrr] at hp
          simpa [homRuleOfSym, posVar_homLhs] using hp
        obtain ⟨i, hi⟩ := (mem_posVar_iff_exists_varAt (h.mapSym σ) p).mp hp'
        rw [RankedTree.subtree_subst_of_varAt hi]
        congr 1
        rw [child_homRun_mk A hWTA h hne hval hl _ hi]
        split_ifs
        · exact (yield_homRun A hWTA h hne (sub [i.val] _) _).symm
        · exact (WTAh.yield_sinkRun none _).symm

theorem isValidRun_homRun [Fintype Δ] [DecidableEq Γ] [DecidableEq Δ] [DecidableEq Q]
    (A : WTAh S rk₁ Q) (hWTA : A.IsWTA)
    (h : TreeHom rk₁ rk₂) (hne : h.IsNonerasing) :
    ∀ (ρ : PreRun rk₁ Q) (hval : PreRun.IsValidRun A.rules ρ),
      PreRun.IsValidRun (homImageWTAh A hWTA h hne).rules (homRun A hWTA h hne ρ hval)
  | .mk r sub, hval => by
    have hmk := (PreRun.isValidRun_mk A.rules r sub).mp hval
    have hd : r.IsDepthOne := ((WTAh.isWTA_iff A).mp hWTA r hmk.1).2
    cases hl : r.lhs with
    | var _ => have hv := r.lhs_not_var; rw [hl, RankedTree.isVar_var] at hv; cases hv
    | node σ ch =>
      have hrr := homRunRule_eq h hne hd hl
      have hl_wta := Rule.lhs_eq_mkWTA_of_isDepthOne hd hl
      rw [homRun_eq_mk_child A hWTA h hne hval, PreRun.isValidRun_mk]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [homImageWTAh, Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and,
          Subtype.exists]
        exact Or.inl ⟨r, hmk.1, rfl⟩
      · intro p hp
        have hp' : p ∈ (h.mapSym σ).posVar := by
          rw [hrr] at hp
          simpa [homRuleOfSym, posVar_homLhs] using hp
        obtain ⟨i, hi⟩ := (mem_posVar_iff_exists_varAt (h.mapSym σ) p).mp hp'
        have hi_pos : [i.val] ∈ r.lhs.posVar := by
          rw [hl_wta]
          exact (RankedTree.cons_mem_posVar_node_iff σ _ i.val []).mpr ⟨i.isLt, by simp⟩
        have hsub_t : (sub [i.val] hi_pos).target = Rule.wtaChildState hd hl i := by
          have hv := hmk.2.1 [i.val] hi_pos
          rw [hl_wta] at hv
          exact Option.some.inj (by simpa [i.isLt] using hv.symm)
        rw [child_homRun_mk A hWTA h hne hval hl _ hi, hrr]
        simp only [homRuleOfSym, varAt_homLhs, hi]
        split_ifs
        · rw [target_homRun, hsub_t]
        · rw [WTAh.target_sinkRun]
      · intro p₁ hp₁ p₂ hp₂ hrel
        have hrel' : (p₁, p₂) ∈ homEquiv (h.mapSym σ) := by rw [hrr] at hrel; exact hrel
        obtain ⟨hprod, hveq⟩ := Finset.mem_filter.mp hrel'
        obtain ⟨hp₁', hp₂'⟩ := Finset.mem_product.mp hprod
        obtain ⟨i, hi₁⟩ := (mem_posVar_iff_exists_varAt (h.mapSym σ) p₁).mp hp₁'
        have hi₂ : (h.mapSym σ).varAt p₂ = some i := hveq.symm.trans hi₁
        rw [child_homRun_mk A hWTA h hne hval hl _ hi₁,
          child_homRun_mk A hWTA h hne hval hl _ hi₂]
        split_ifs
        · rfl
        · rw [yield_homRun, WTAh.yield_sinkRun]
        · rw [yield_homRun, WTAh.yield_sinkRun]
        · rfl
      · intro p hp
        have hp' : p ∈ (h.mapSym σ).posVar := by
          rw [hrr] at hp
          simpa [homRuleOfSym, posVar_homLhs] using hp
        obtain ⟨i, hi⟩ := (mem_posVar_iff_exists_varAt (h.mapSym σ) p).mp hp'
        rw [child_homRun_mk A hWTA h hne hval hl _ hi]
        split_ifs
        · exact isValidRun_homRun A hWTA h hne (sub [i.val] _) _
        · exact WTAh.isValidRun_sinkRun (isEqRestricted_homImageWTAh A hWTA h hne) _

/-- Finite fiber `{ρ valid in A | h(yield ρ) = t ∧ target ρ = q ∧ h^R(ρ) = ϑ}`. -/
def homRunFiber [Fintype Γ] [Fintype Δ] [DecidableEq Γ] [DecidableEq Δ] [DecidableEq Q]
    (A : WTAh S rk₁ Q) (hWTA : A.IsWTA)
    (h : TreeHom rk₁ rk₂) (hne : h.IsNonerasing)
    (q : Q) (ϑ : PreRun rk₂ (Option Q)) : Finset (PreRun rk₁ Q) :=
  (((h.preimageFinset ϑ.yield).biUnion fun s ↦ PreRun.runsFor A.rules s q).attach.filter
    fun x ↦ homRun A hWTA h hne x.1
      ((PreRun.mem_runsFor A.rules _ q x.1).mp
        (Finset.mem_biUnion.mp x.2).choose_spec.2).1 = ϑ).image Subtype.val

theorem mem_homRunFiber [Fintype Γ] [Fintype Δ] [DecidableEq Γ] [DecidableEq Δ] [DecidableEq Q]
    (A : WTAh S rk₁ Q) (hWTA : A.IsWTA)
    (h : TreeHom rk₁ rk₂) (hne : h.IsNonerasing) (hnd : h.IsNondeleting)
    (q : Q) (ϑ : PreRun rk₂ (Option Q)) (ρ : PreRun rk₁ Q) :
    ρ ∈ homRunFiber A hWTA h hne q ϑ ↔
      ∃ hval : PreRun.IsValidRun A.rules ρ,
        h.eval ρ.yield = ϑ.yield ∧ ρ.target = q ∧ homRun A hWTA h hne ρ hval = ϑ := by
  simp only [homRunFiber, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
    Subtype.exists]
  constructor
  · rintro ⟨ρ', hmem, hhom, rfl⟩
    simp only [Finset.mem_biUnion, TreeHom.mem_preimageFinset hne hnd,
      PreRun.mem_runsFor] at hmem
    obtain ⟨s, hs, hval, hy, htg⟩ := hmem
    exact ⟨hval, hy.symm ▸ hs, htg, hhom⟩
  · rintro ⟨hval, hs, htg, hhom⟩
    refine ⟨ρ, ?_, hhom, rfl⟩
    simp only [Finset.mem_biUnion, TreeHom.mem_preimageFinset hne hnd, PreRun.mem_runsFor]
    exact ⟨ρ.yield, hs, hval, rfl, htg⟩

private theorem mkWTA_run_from_children {A : WTAh S rk₁ Q} {r : Rule rk₁ Q}
    (hr : r ∈ A.rules) (hlin : r.IsLinear) (hd : r.IsDepthOne)
    {σ : Γ} {ch : Fin (rk₁ σ) → RankedTree rk₁ Q} (hl : r.lhs = .node σ ch)
    (f : Fin (rk₁ σ) → PreRun rk₁ Q)
    (hvf : ∀ i, PreRun.IsValidRun A.rules (f i) ∧ (f i).target = Rule.wtaChildState hd hl i) :
    ∃ (sub : (p : Pos) → p ∈ r.lhs.posVar → PreRun rk₁ Q),
      PreRun.IsValidRun A.rules (PreRun.mk r sub) ∧
      (∀ i : Fin (rk₁ σ),
        sub [i.val] (by
          rw [Rule.lhs_eq_mkWTA_of_isDepthOne hd hl]
          exact (RankedTree.cons_mem_posVar_node_iff σ _ i.val []).mpr ⟨i.isLt, by simp⟩) = f i) ∧
      A.runWeight (PreRun.mk r sub) = A.wt r * ∏ i : Fin (rk₁ σ), A.runWeight (f i) := by
  have hl_wta := Rule.lhs_eq_mkWTA_of_isDepthOne hd hl
  let sub : (p : Pos) → p ∈ r.lhs.posVar → PreRun rk₁ Q := fun p hp ↦
    match p with
    | [a] =>
      have ha : a < rk₁ σ := by
        rw [hl_wta] at hp
        exact ((RankedTree.cons_mem_posVar_node_iff σ _ a []).mp hp).1
      f ⟨a, ha⟩
    | [] => False.elim (by rw [hl_wta] at hp; simp at hp)
    | _ :: _ :: _ =>
      False.elim (by
        rw [hl_wta] at hp
        obtain ⟨_, hq⟩ := (RankedTree.cons_mem_posVar_node_iff σ _ _ _).mp hp
        simp at hq)
  refine ⟨sub, ?_, fun i ↦ rfl, ?_⟩
  · rw [PreRun.isValidRun_mk]
    refine ⟨hr, ?_, ?_, ?_⟩
    · intro p hp
      have hp' : p ∈ (RankedTree.node σ fun i ↦
          RankedTree.var (Rule.wtaChildState hd hl i)).posVar := hl_wta ▸ hp
      cases p with
      | nil => simp at hp'
      | cons a q' =>
        obtain ⟨ha, hq'⟩ := (RankedTree.cons_mem_posVar_node_iff σ _ a q').mp hp'
        have hq_nil : q' = [] := Finset.mem_singleton.mp hq'
        subst hq_nil
        rw [hl_wta]
        simp only [RankedTree.varAt_node_cons, ha, ↓reduceDIte, RankedTree.varAt_var_nil]
        exact congrArg some (hvf ⟨a, ha⟩).2.symm
    · intro p₁ _ p₂ _ hrel
      have h12 : p₁ = p₂ := (Rule.isLinear_iff r).mp hlin (p₁, p₂) hrel
      subst h12
      rfl
    · intro p hp
      have hp' : p ∈ (RankedTree.node σ fun i ↦
          RankedTree.var (Rule.wtaChildState hd hl i)).posVar := hl_wta ▸ hp
      cases p with
      | nil => simp at hp'
      | cons a q' =>
        obtain ⟨ha, hq'⟩ := (RankedTree.cons_mem_posVar_node_iff σ _ a q').mp hp'
        have hq_nil : q' = [] := Finset.mem_singleton.mp hq'
        subst hq_nil
        exact (hvf ⟨a, ha⟩).1
  · rw [WTAh.runWeight_mk]
    congr 1
    have hmk_eq : r = Rule.mkWTA σ (Rule.wtaChildState hd hl) r.target :=
      Rule.eq_mkWTA_of_isWTA hlin hd hl
    have hpos_eq : r.lhs.posVar =
        (Rule.mkWTA σ (Rule.wtaChildState hd hl) r.target).lhs.posVar :=
      congrArg (fun x : Rule rk₁ Q ↦ x.lhs.posVar) hmk_eq
    have hcongr :
        ∏ p ∈ r.lhs.posVar.attach, A.runWeight (sub p.1 p.2) =
        ∏ p ∈ (Rule.mkWTA σ (Rule.wtaChildState hd hl) r.target).lhs.posVar.attach,
          A.runWeight (sub p.1 (hpos_eq.symm ▸ p.2)) := by
      refine Finset.prod_bij (fun p _ ↦ ⟨p.1, hpos_eq ▸ p.2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_attach _ _
      · intro a _ b _ h; exact Subtype.ext (Subtype.mk.inj h)
      · intro ⟨p, hp⟩ _; exact ⟨⟨p, hpos_eq.symm ▸ hp⟩, Finset.mem_attach _ _, rfl⟩
      · intro _ _; rfl
    rw [hcongr, WTAh.prod_posVar_mkWTA (S := S) σ (Rule.wtaChildState hd hl) r.target
      (fun p hp ↦ A.runWeight (sub p (hpos_eq.symm ▸ hp)))]

/-- Weight of a valid non-sink run `ϑ` of `homImageWTAh A hWTA h hne` equals the sum of weights of
all valid runs `ρ` of `A` mapping to `ϑ` under `h^R`. -/
theorem runWeight_homImageWTAh_eq_sum_fiber [Fintype Γ] [Fintype Δ]
    [DecidableEq Γ] [DecidableEq Δ] [DecidableEq Q]
    (A : WTAh S rk₁ Q) (hWTA : A.IsWTA)
    (h : TreeHom rk₁ rk₂) (hne : h.IsNonerasing) (hnd : h.IsNondeleting) :
    ∀ (ϑ : PreRun rk₂ (Option Q)) (q : Q),
      PreRun.IsValidRun (homImageWTAh A hWTA h hne).rules ϑ →
      ϑ.target = some q →
      (homImageWTAh A hWTA h hne).runWeight ϑ =
        ∑ ρ ∈ homRunFiber A hWTA h hne q ϑ, A.runWeight ρ := by
  intro ϑ
  induction ϑ with
  | mk r' sub' ih =>
    intro q hval htg
    have hmk := (PreRun.isValidRun_mk _ r' sub').mp hval
    have hEqR := isEqRestricted_homImageWTAh A hWTA h hne
    have hwt_r' : (homImageWTAh A hWTA h hne).wt r' =
        ∑ x ∈ A.rules.attach.filter (fun x ↦
          homRunRule h hne x.1 ((WTAh.isWTA_iff A).mp hWTA x.1 x.2).2 = r'), A.wt x.1 := by
      dsimp only [homImageWTAh]
      have htg' : r'.target = some q := htg
      rw [htg']
    rw [WTAh.runWeight_mk, hwt_r', Finset.sum_mul]
    let R_f := A.rules.attach.filter (fun x ↦
      homRunRule h hne x.1 ((WTAh.isWTA_iff A).mp hWTA x.1 x.2).2 = r')
    let F_tot := homRunFiber A hWTA h hne q (PreRun.mk r' sub')
    have hpart :
        ∑ ρ ∈ F_tot, A.runWeight ρ =
        ∑ y ∈ R_f, ∑ ρ ∈ F_tot.filter (fun ρ ↦ ρ.rootRule = y.1), A.runWeight ρ := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext ρ
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · intro hρ
          obtain ⟨hvr, _, _, hhom⟩ := (mem_homRunFiber A hWTA h hne hnd q _ ρ).mp hρ
          cases ρ with
          | mk r sub =>
            have hr : r ∈ A.rules := ((PreRun.isValidRun_mk A.rules r sub).mp hvr).1
            have hr_eq : homRunRule h hne r ((WTAh.isWTA_iff A).mp hWTA r hr).2 = r' := by
              have h1 := congrArg PreRun.rootRule hhom
              rw [rootRule_homRun] at h1
              exact h1
            exact ⟨⟨r, hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hr_eq⟩, hρ, rfl⟩
        · rintro ⟨_, _, hρ, _⟩
          exact hρ
      · intro y₁ _ y₂ _ hne_y
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro ρ h₁ h₂
        have hne_y' :=
          (Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2
        exact hne_y (Subtype.ext hne_y')
    rw [show (∑ ρ ∈ homRunFiber A hWTA h hne q (PreRun.mk r' sub'), A.runWeight ρ) =
        ∑ ρ ∈ F_tot, A.runWeight ρ from rfl, hpart]
    refine Finset.sum_congr rfl fun ⟨r, hr⟩ hy ↦ ?_
    have hr_eq : homRunRule h hne r ((WTAh.isWTA_iff A).mp hWTA r hr).2 = r' :=
      (Finset.mem_filter.mp hy).2
    have hlin := ((WTAh.isWTA_iff A).mp hWTA r hr).1
    have hd := ((WTAh.isWTA_iff A).mp hWTA r hr).2
    cases hl : r.lhs with
    | var _ => have hv := r.lhs_not_var; rw [hl, RankedTree.isVar_var] at hv; cases hv
    | node σ ch =>
      have htg_r : r.target = q := by
        have h1 := congrArg Rule.target hr_eq
        rw [homRunRule_target] at h1
        exact Option.some.inj (h1.trans htg)
      have hrr : r' = homRuleOfSym h hne σ (Rule.wtaChildState hd hl) r.target :=
        hr_eq.symm.trans (homRunRule_eq h hne hd hl)
      let pOf : Fin (rk₁ σ) → {p // p ∈ r'.lhs.posVar} := fun i ↦
        have hsi := (firstPosOfVar_isSome_iff (h.mapSym σ) i).mpr
          ((TreeHom.isNondeleting_iff h).mp hnd σ i)
        let p_i := (firstPosOfVar (h.mapSym σ) i).get hsi
        ⟨p_i, by
          rw [hrr]
          simp only [homRuleOfSym, posVar_homLhs]
          exact (firstPosOfVar_eq_some_iff (h.mapSym σ) i p_i (Option.some_get hsi).symm).1⟩
      have hpOf_fp : ∀ i : Fin (rk₁ σ), firstPosOfVar (h.mapSym σ) i = some (pOf i).1 :=
        fun i ↦ (Option.some_get ((firstPosOfVar_isSome_iff (h.mapSym σ) i).mpr
          ((TreeHom.isNondeleting_iff h).mp hnd σ i))).symm
      have hpOf_var : ∀ i : Fin (rk₁ σ), (h.mapSym σ).varAt (pOf i).1 = some i :=
        fun i ↦ (firstPosOfVar_eq_some_iff (h.mapSym σ) i (pOf i).1 (hpOf_fp i)).2.1
      have hpOf_inj : Function.Injective pOf := by
        intro i₁ i₂ heq
        have hv : (pOf i₁).1 = (pOf i₂).1 := congrArg Subtype.val heq
        have h1 := hpOf_var i₁
        rw [hv] at h1
        exact Option.some.inj (h1.symm.trans (hpOf_var i₂))
      have hpOf_tg : ∀ i : Fin (rk₁ σ),
          (sub' (pOf i).1 (pOf i).2).target = some (Rule.wtaChildState hd hl i) := by
        intro i
        have hv := hmk.2.1 (pOf i).1 (pOf i).2
        have hvar_eq := congrArg (fun x : Rule rk₂ (Option Q) ↦ x.lhs.varAt (pOf i).1) hrr
        rw [hvar_eq] at hv
        exact Option.some.inj (by simpa [homRuleOfSym, varAt_homLhs, hpOf_var i, hpOf_fp i]
          using hv.symm)
      have hprod_sub :
          ∏ p ∈ r'.lhs.posVar.attach, (homImageWTAh A hWTA h hne).runWeight (sub' p.1 p.2) =
          ∏ i : Fin (rk₁ σ),
            (homImageWTAh A hWTA h hne).runWeight (sub' (pOf i).1 (pOf i).2) := by
        symm
        rw [← Finset.prod_image
          (f := fun p : {p // p ∈ r'.lhs.posVar} ↦
            (homImageWTAh A hWTA h hne).runWeight (sub' p.1 p.2))
          (fun _ _ _ _ h ↦ hpOf_inj h)]
        refine Finset.prod_subset (Finset.subset_univ _) ?_
        intro ⟨p, hp⟩ _ hnot
        have hp_u : p ∈ (h.mapSym σ).posVar := by
          rw [hrr] at hp
          simpa [homRuleOfSym, posVar_homLhs] using hp
        obtain ⟨i, hi⟩ := (mem_posVar_iff_exists_varAt (h.mapSym σ) p).mp hp_u
        have hfp_ne : firstPosOfVar (h.mapSym σ) i ≠ some p := by
          intro hfp
          refine hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, Subtype.ext ?_⟩)
          exact Option.some.inj ((hpOf_fp i).symm.trans hfp)
        have hbot : (sub' p hp).target = none := by
          have hv := hmk.2.1 p hp
          have hvar_eq := congrArg (fun x : Rule rk₂ (Option Q) ↦ x.lhs.varAt p) hrr
          rw [hvar_eq] at hv
          exact Option.some.inj (by simpa [homRuleOfSym, varAt_homLhs, hi, hfp_ne] using hv.symm)
        rw [WTAh.eq_sinkRun_of_target_eq_bot hEqR (hmk.2.2.2 p hp) hbot,
          WTAh.runWeight_sinkRun hEqR]
      rw [hprod_sub]
      let fib : Fin (rk₁ σ) → Finset (PreRun rk₁ Q) := fun i ↦
        homRunFiber A hWTA h hne (Rule.wtaChildState hd hl i) (sub' (pOf i).1 (pOf i).2)
      have hprod_ih :
          (∏ i : Fin (rk₁ σ),
            (homImageWTAh A hWTA h hne).runWeight (sub' (pOf i).1 (pOf i).2)) =
          ∏ i : Fin (rk₁ σ), ∑ ρ_i ∈ fib i, A.runWeight ρ_i := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        exact ih (pOf i).1 (pOf i).2 (Rule.wtaChildState hd hl i) (hmk.2.2.2 _ _) (hpOf_tg i)
      rw [hprod_ih, Finset.prod_univ_sum, Finset.mul_sum]
      have hl_wta := Rule.lhs_eq_mkWTA_of_isDepthOne hd hl
      let mkSub : ((i : Fin (rk₁ σ)) → PreRun rk₁ Q) →
          (p : Pos) → p ∈ r.lhs.posVar → PreRun rk₁ Q := fun f p hp ↦
        match p with
        | [a] =>
          have ha : a < rk₁ σ := by
            rw [hl_wta] at hp
            exact ((RankedTree.cons_mem_posVar_node_iff σ _ a []).mp hp).1
          f ⟨a, ha⟩
        | [] => False.elim (by rw [hl_wta] at hp; simp at hp)
        | _ :: _ :: _ =>
          False.elim (by
            rw [hl_wta] at hp
            obtain ⟨_, hq⟩ := (RankedTree.cons_mem_posVar_node_iff σ _ _ _).mp hp
            simp at hq)
      have hmk_valid : ∀ f ∈ Fintype.piFinset fib,
          ∃ hvf : PreRun.IsValidRun A.rules (PreRun.mk r (mkSub f)),
            homRun A hWTA h hne (PreRun.mk r (mkSub f)) hvf = PreRun.mk r' sub' := by
        intro f hf
        rw [Fintype.mem_piFinset] at hf
        have hfi : ∀ i, ∃ hvi : PreRun.IsValidRun A.rules (f i),
            h.eval (f i).yield = (sub' (pOf i).1 (pOf i).2).yield ∧
            (f i).target = Rule.wtaChildState hd hl i ∧
            homRun A hWTA h hne (f i) hvi = sub' (pOf i).1 (pOf i).2 :=
          fun i ↦ (mem_homRunFiber A hWTA h hne hnd _ _ (f i)).mp (hf i)
        obtain ⟨sub_tmp, hval_tmp, hch_tmp, _⟩ :=
          mkWTA_run_from_children hr hlin hd hl f fun i ↦
            ⟨(hfi i).choose, (hfi i).choose_spec.2.1⟩
        have hsub_eq : sub_tmp = mkSub f := by
          funext p hp
          have hp' : p ∈ (RankedTree.node σ fun i ↦
              RankedTree.var (Rule.wtaChildState hd hl i)).posVar := hl_wta ▸ hp
          cases p with
          | nil => simp at hp'
          | cons a q' =>
            obtain ⟨ha, hq'⟩ := (RankedTree.cons_mem_posVar_node_iff σ _ a q').mp hp'
            have hq_nil : q' = [] := Finset.mem_singleton.mp hq'
            subst hq_nil
            exact hch_tmp ⟨a, ha⟩
        have hvf : PreRun.IsValidRun A.rules (PreRun.mk r (mkSub f)) := hsub_eq ▸ hval_tmp
        refine ⟨hvf, ?_⟩
        rw [homRun_eq_mk_child A hWTA h hne hvf]
        refine PreRun.mk_eq_of_eq hr_eq fun p hp₁ hp₂ ↦ ?_
        have hp_u : p ∈ (h.mapSym σ).posVar := by
          rw [hrr] at hp₂
          simpa [homRuleOfSym, posVar_homLhs] using hp₂
        obtain ⟨i, hi⟩ := (mem_posVar_iff_exists_varAt (h.mapSym σ) p).mp hp_u
        rw [child_homRun_mk A hWTA h hne hvf hl _ hi]
        split_ifs with hfp
        · have hp_eq : p = (pOf i).1 := Option.some.inj (hfp.symm.trans (hpOf_fp i))
          subst hp_eq
          exact (hfi i).choose_spec.2.2
        · have hbot : (sub' p hp₂).target = none := by
            have hv := hmk.2.1 p hp₂
            have hvar_eq := congrArg (fun x : Rule rk₂ (Option Q) ↦ x.lhs.varAt p) hrr
            rw [hvar_eq] at hv
            exact Option.some.inj (by simpa [homRuleOfSym, varAt_homLhs, hi, hfp] using hv.symm)
          have hrel : (p, (pOf i).1) ∈ r'.equiv := by
            rw [congrArg Rule.equiv hrr]
            have hpi_pos := (firstPosOfVar_eq_some_iff (h.mapSym σ) i (pOf i).1 (hpOf_fp i)).1
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨hp_u, hpi_pos⟩, hi.trans (hpOf_var i).symm⟩
          have hy_eq : (sub' p hp₂).yield = (sub' (pOf i).1 (pOf i).2).yield :=
            hmk.2.2.1 p hp₂ (pOf i).1 (pOf i).2 hrel
          dsimp only [mkSub]
          rw [(hfi i).choose_spec.1, ← hy_eq]
          exact (WTAh.eq_sinkRun_of_target_eq_bot hEqR (hmk.2.2.2 p hp₂) hbot).symm
      refine Finset.sum_bij (fun f _ ↦ PreRun.mk r (mkSub f)) ?_ ?_ ?_ ?_
      · intro f hf
        obtain ⟨hvf, hhom⟩ := hmk_valid f hf
        refine Finset.mem_filter.mpr ⟨(mem_homRunFiber A hWTA h hne hnd q _ _).mpr
          ⟨hvf, ?_, htg_r, hhom⟩, rfl⟩
        rw [← yield_homRun A hWTA h hne _ hvf, hhom]
      · intro f₁ _ f₂ _ heq
        funext i
        have hi_pos : [i.val] ∈ r.lhs.posVar := by
          rw [hl_wta]
          exact (RankedTree.cons_mem_posVar_node_iff σ _ i.val []).mpr ⟨i.isLt, by simp⟩
        have hch_eq := PreRun.child_eq_of_eq heq [i.val] hi_pos hi_pos
        simpa [PreRun.child, mkSub] using hch_eq
      · intro ρ hρ_filt
        obtain ⟨hρ_fib, hroot_ρ⟩ := Finset.mem_filter.mp hρ_filt
        obtain ⟨hvr, _, _, hhom_ρ⟩ := (mem_homRunFiber A hWTA h hne hnd q _ ρ).mp hρ_fib
        cases ρ with
        | mk r₀ sub₀ =>
          rw [PreRun.rootRule_mk] at hroot_ρ
          subst hroot_ρ
          have hmk₀ := (PreRun.isValidRun_mk A.rules r₀ sub₀).mp hvr
          let f : Fin (rk₁ σ) → PreRun rk₁ Q := fun i ↦
            sub₀ [i.val] (by
              rw [hl_wta]
              exact (RankedTree.cons_mem_posVar_node_iff σ _ i.val []).mpr ⟨i.isLt, by simp⟩)
          have hf_mem : f ∈ Fintype.piFinset fib := by
            rw [Fintype.mem_piFinset]
            intro i
            rw [mem_homRunFiber A hWTA h hne hnd]
            have hvi : PreRun.IsValidRun A.rules (f i) := hmk₀.2.2.2 _ _
            have hti : (f i).target = Rule.wtaChildState hd hl i := by
              have hi_pos : [i.val] ∈ r₀.lhs.posVar := by
                rw [hl_wta]
                exact (RankedTree.cons_mem_posVar_node_iff σ _ i.val []).mpr ⟨i.isLt, by simp⟩
              have hv := hmk₀.2.1 [i.val] hi_pos
              rw [hl_wta] at hv
              exact Option.some.inj (by simpa [f, i.isLt] using hv.symm)
            have hhom_i : homRun A hWTA h hne (f i) hvi = sub' (pOf i).1 (pOf i).2 := by
              have hrt : (homRun A hWTA h hne (.mk r₀ sub₀) hvr).rootRule = r' :=
                (rootRule_homRun A hWTA h hne hvr).trans hr_eq
              have hpos_eq : (homRun A hWTA h hne (.mk r₀ sub₀) hvr).rootRule.lhs.posVar =
                  r'.lhs.posVar := congrArg (fun x : Rule rk₂ (Option Q) ↦ x.lhs.posVar) hrt
              have hp1 : (pOf i).1 ∈ (homRun A hWTA h hne (.mk r₀ sub₀) hvr).rootRule.lhs.posVar :=
                hpos_eq.symm ▸ (pOf i).2
              have hch_at := PreRun.child_eq_of_eq hhom_ρ (pOf i).1 hp1 (pOf i).2
              rw [child_homRun_mk A hWTA h hne hvr hl hp1 (hpOf_var i)] at hch_at
              simpa [hpOf_fp i, f, PreRun.child] using hch_at
            have hy_i : h.eval (f i).yield = (sub' (pOf i).1 (pOf i).2).yield := by
              rw [← yield_homRun A hWTA h hne (f i) hvi, hhom_i]
            exact ⟨hvi, hy_i, hti, hhom_i⟩
          refine ⟨f, hf_mem, PreRun.mk_eq_of_eq rfl fun p hp₁ _ ↦ ?_⟩
          have hp' : p ∈ (RankedTree.node σ fun i ↦
              RankedTree.var (Rule.wtaChildState hd hl i)).posVar := hl_wta ▸ hp₁
          cases p with
          | nil => simp at hp'
          | cons a q' =>
            obtain ⟨ha, hq'⟩ := (RankedTree.cons_mem_posVar_node_iff σ _ a q').mp hp'
            have hq_nil : q' = [] := Finset.mem_singleton.mp hq'
            subst hq_nil
            rfl
      · intro f hf
        rw [Fintype.mem_piFinset] at hf
        have hfi : ∀ i, PreRun.IsValidRun A.rules (f i) ∧
            (f i).target = Rule.wtaChildState hd hl i := fun i ↦ by
          obtain ⟨hvi, _, hti, _⟩ := (mem_homRunFiber A hWTA h hne hnd _ _ (f i)).mp (hf i)
          exact ⟨hvi, hti⟩
        obtain ⟨sub_tmp, _, hch_tmp, hwt_tmp⟩ := mkWTA_run_from_children hr hlin hd hl f hfi
        have hsub_eq : sub_tmp = mkSub f := by
          funext p hp
          have hp' : p ∈ (RankedTree.node σ fun i ↦
              RankedTree.var (Rule.wtaChildState hd hl i)).posVar := hl_wta ▸ hp
          cases p with
          | nil => simp at hp'
          | cons a q' =>
            obtain ⟨ha, hq'⟩ := (RankedTree.cons_mem_posVar_node_iff σ _ a q').mp hp'
            have hq_nil : q' = [] := Finset.mem_singleton.mp hq'
            subst hq_nil
            exact hch_tmp ⟨a, ha⟩
        rw [← hsub_eq, hwt_tmp]

/-- Lemma (`lm:WTAh for hom image`, `main.tex:483-514`): for a commutative semiring `S`, a
classical `WTA` `A`, and a nonerasing and nondeleting tree homomorphism `h`, the eq-restricted
`WTAh` `homImageWTAh A hWTA h hne` recognizes the homomorphic image tree series `h_⟦A⟧`. -/
theorem series_homImageWTAh [Finite Γ] [Fintype Δ]
    [DecidableEq Γ] [DecidableEq Δ] [DecidableEq Q]
    (A : WTAh S rk₁ Q) (hWTA : A.IsWTA)
    (h : TreeHom rk₁ rk₂) (hne : h.IsNonerasing) (hnd : h.IsNondeleting) :
    (homImageWTAh A hWTA h hne).series = TreeHom.homImage h A.series := by
  have : Fintype Γ := Fintype.ofFinite Γ
  funext t
  rw [TreeHom.homImage_eq_sum_preimageFinset hne hnd, WTAh.series_eq_sum]
  change ∑ q' ∈ A.final.image some, (homImageWTAh A hWTA h hne).wtState q' t = _
  rw [Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
  have hwt_state : ∀ q : Q,
      (homImageWTAh A hWTA h hne).wtState (some q) t =
        ∑ s ∈ h.preimageFinset t, A.wtState q s := by
    intro q
    rw [WTAh.wtState_eq_sum]
    have hsum_s :
        ∑ s ∈ h.preimageFinset t, A.wtState q s =
        ∑ ρ ∈ (h.preimageFinset t).biUnion fun s ↦ PreRun.runsFor A.rules s q,
          A.runWeight ρ := by
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun s _ ↦ WTAh.wtState_eq_sum A q s
      · intro s₁ _ s₂ _ hne_s
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro ρ h₁ h₂
        have hy₁ := ((PreRun.mem_runsFor A.rules s₁ q ρ).mp h₁).2.1
        have hy₂ := ((PreRun.mem_runsFor A.rules s₂ q ρ).mp h₂).2.1
        exact hne_s (hy₁.symm.trans hy₂)
    rw [hsum_s]
    have hfib_sum :
        ∑ ϑ ∈ PreRun.runsFor (homImageWTAh A hWTA h hne).rules t (some q),
          (homImageWTAh A hWTA h hne).runWeight ϑ =
        ∑ ϑ ∈ PreRun.runsFor (homImageWTAh A hWTA h hne).rules t (some q),
          ∑ ρ ∈ homRunFiber A hWTA h hne q ϑ, A.runWeight ρ := by
      refine Finset.sum_congr rfl fun ϑ hϑ ↦ ?_
      obtain ⟨hval, _, htg⟩ := (PreRun.mem_runsFor _ t (some q) ϑ).mp hϑ
      exact runWeight_homImageWTAh_eq_sum_fiber A hWTA h hne hnd ϑ q hval htg
    rw [hfib_sum, ← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext ρ
      simp only [Finset.mem_biUnion, TreeHom.mem_preimageFinset hne hnd, PreRun.mem_runsFor]
      constructor
      · rintro ⟨ϑ, ⟨_, hy_ϑ, _⟩, hρ_fib⟩
        obtain ⟨hvr, hs, htg, _⟩ := (mem_homRunFiber A hWTA h hne hnd q ϑ ρ).mp hρ_fib
        exact ⟨ρ.yield, hs.trans hy_ϑ, hvr, rfl, htg⟩
      · rintro ⟨s, hs, hvr, hy, htg⟩
        refine ⟨homRun A hWTA h hne ρ hvr, ?_,
          (mem_homRunFiber A hWTA h hne hnd q _ ρ).mpr
            ⟨hvr, (yield_homRun A hWTA h hne ρ hvr).symm, htg, rfl⟩⟩
        refine ⟨isValidRun_homRun A hWTA h hne ρ hvr, ?_, ?_⟩
        · rw [yield_homRun, hy, hs]
        · rw [target_homRun, htg]
    · intro ϑ₁ _ ϑ₂ _ hne_ϑ
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ρ h₁ h₂
      obtain ⟨_, _, _, hh₁⟩ := (mem_homRunFiber A hWTA h hne hnd q ϑ₁ ρ).mp h₁
      obtain ⟨_, _, _, hh₂⟩ := (mem_homRunFiber A hWTA h hne hnd q ϑ₂ ρ).mp h₂
      exact hne_ϑ (hh₁.symm.trans hh₂)
  simp_rw [hwt_state, WTAh.series_eq_sum]
  exact Finset.sum_comm

/-- Every accepting run `ϑ` of `homImageWTAh A hWTA h hne` has an accepting preimage run `ρ` of
`A` under `h^R` with `h(yield ρ) = yield ϑ`. -/
theorem exists_acceptingRun_homRun_eq [Finite Γ] [Fintype Δ]
    [DecidableEq Γ] [DecidableEq Δ] [DecidableEq Q]
    (A : WTAh S rk₁ Q) (hWTA : A.IsWTA)
    (h : TreeHom rk₁ rk₂) (hne : h.IsNonerasing) (hnd : h.IsNondeleting)
    {ϑ : PreRun rk₂ (Option Q)} (hacc : (homImageWTAh A hWTA h hne).IsAcceptingRun ϑ) :
    ∃ (ρ : PreRun rk₁ Q) (hval : PreRun.IsValidRun A.rules ρ),
      A.IsAcceptingRun ρ ∧ homRun A hWTA h hne ρ hval = ϑ ∧ h.eval ρ.yield = ϑ.yield := by
  have : Fintype Γ := Fintype.ofFinite Γ
  obtain ⟨hval', hwt_ne, hfin'⟩ := (WTAh.isAcceptingRun_iff _ ϑ).mp hacc
  simp only [homImageWTAh, Finset.mem_image] at hfin'
  obtain ⟨q, hq_fin, hq_tg⟩ := hfin'
  rw [runWeight_homImageWTAh_eq_sum_fiber A hWTA h hne hnd ϑ q hval' hq_tg.symm] at hwt_ne
  obtain ⟨ρ, hρ_fib, hρ_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hwt_ne
  obtain ⟨hval, hy, htg, hhom⟩ := (mem_homRunFiber A hWTA h hne hnd q ϑ ρ).mp hρ_fib
  exact ⟨ρ, hval, (WTAh.isAcceptingRun_iff A ρ).mpr ⟨hval, hρ_ne, htg.symm ▸ hq_fin⟩, hhom, hy⟩

/-- Every valid non-sink run `ϑ` of `homImageWTAh A hWTA h hne` has a valid preimage run `ρ` of
`A` under `h^R`. -/
theorem exists_validRun_homRun_eq [Fintype Δ]
    [DecidableEq Γ] [DecidableEq Δ] [DecidableEq Q]
    (A : WTAh S rk₁ Q) (hWTA : A.IsWTA)
    (h : TreeHom rk₁ rk₂) (hne : h.IsNonerasing) (hnd : h.IsNondeleting) :
    ∀ (ϑ : PreRun rk₂ (Option Q)) (q : Q),
      PreRun.IsValidRun (homImageWTAh A hWTA h hne).rules ϑ →
      ϑ.target = some q →
      ∃ (ρ : PreRun rk₁ Q) (hval : PreRun.IsValidRun A.rules ρ),
        ρ.target = q ∧ homRun A hWTA h hne ρ hval = ϑ := by
  intro ϑ
  induction ϑ with
  | mk r' sub' ih =>
    intro q hval htg
    have hmk := (PreRun.isValidRun_mk _ r' sub').mp hval
    have hEqR := isEqRestricted_homImageWTAh A hWTA h hne
    have hr'_mem := hmk.1
    simp only [homImageWTAh, Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and,
      Finset.mem_univ, Subtype.exists] at hr'_mem
    rcases hr'_mem with ⟨r, hr, hr_eq⟩ | ⟨δ, hδ⟩
    · have hlin := ((WTAh.isWTA_iff A).mp hWTA r hr).1
      have hd := ((WTAh.isWTA_iff A).mp hWTA r hr).2
      cases hl : r.lhs with
      | var _ => have hv := r.lhs_not_var; rw [hl, RankedTree.isVar_var] at hv; cases hv
      | node σ ch =>
        have htg_r : r.target = q := by
          have h1 := congrArg Rule.target hr_eq
          rw [homRunRule_target] at h1
          exact Option.some.inj (h1.trans htg)
        have hrr : r' = homRuleOfSym h hne σ (Rule.wtaChildState hd hl) r.target :=
          hr_eq.symm.trans (homRunRule_eq h hne hd hl)
        let pOf : Fin (rk₁ σ) → {p // p ∈ r'.lhs.posVar} := fun i ↦
          have hsi := (firstPosOfVar_isSome_iff (h.mapSym σ) i).mpr
            ((TreeHom.isNondeleting_iff h).mp hnd σ i)
          let p_i := (firstPosOfVar (h.mapSym σ) i).get hsi
          ⟨p_i, by
            rw [hrr]
            simp only [homRuleOfSym, posVar_homLhs]
            exact (firstPosOfVar_eq_some_iff (h.mapSym σ) i p_i (Option.some_get hsi).symm).1⟩
        have hpOf_fp : ∀ i : Fin (rk₁ σ), firstPosOfVar (h.mapSym σ) i = some (pOf i).1 :=
          fun i ↦ (Option.some_get ((firstPosOfVar_isSome_iff (h.mapSym σ) i).mpr
            ((TreeHom.isNondeleting_iff h).mp hnd σ i))).symm
        have hpOf_var : ∀ i : Fin (rk₁ σ), (h.mapSym σ).varAt (pOf i).1 = some i :=
          fun i ↦ (firstPosOfVar_eq_some_iff (h.mapSym σ) i (pOf i).1 (hpOf_fp i)).2.1
        have hch_ex : ∀ i : Fin (rk₁ σ),
            ∃ (ρ_i : PreRun rk₁ Q) (hvi : PreRun.IsValidRun A.rules ρ_i),
              ρ_i.target = Rule.wtaChildState hd hl i ∧
              homRun A hWTA h hne ρ_i hvi = sub' (pOf i).1 (pOf i).2 := by
          intro i
          have hv := hmk.2.1 (pOf i).1 (pOf i).2
          have hvar_eq := congrArg (fun x : Rule rk₂ (Option Q) ↦ x.lhs.varAt (pOf i).1) hrr
          rw [hvar_eq] at hv
          have hti : (sub' (pOf i).1 (pOf i).2).target = some (Rule.wtaChildState hd hl i) :=
            Option.some.inj (by simpa [homRuleOfSym, varAt_homLhs, hpOf_var i, hpOf_fp i]
              using hv.symm)
          exact ih (pOf i).1 (pOf i).2 (Rule.wtaChildState hd hl i) (hmk.2.2.2 _ _) hti
        obtain ⟨sub₀, hval_ρ, hch_ρ, _⟩ :=
          mkWTA_run_from_children hr hlin hd hl (fun i ↦ (hch_ex i).choose)
            (fun i ↦ ⟨(hch_ex i).choose_spec.choose, (hch_ex i).choose_spec.choose_spec.1⟩)
        refine ⟨PreRun.mk r sub₀, hval_ρ, htg_r, ?_⟩
        rw [homRun_eq_mk_child A hWTA h hne hval_ρ]
        refine PreRun.mk_eq_of_eq hr_eq fun p hp₁ hp₂ ↦ ?_
        have hp_u : p ∈ (h.mapSym σ).posVar := by
          rw [hrr] at hp₂
          simpa [homRuleOfSym, posVar_homLhs] using hp₂
        obtain ⟨i, hi⟩ := (mem_posVar_iff_exists_varAt (h.mapSym σ) p).mp hp_u
        rw [child_homRun_mk A hWTA h hne hval_ρ hl _ hi]
        have hsub_i : sub₀ [i.val] (by
            rw [Rule.lhs_eq_mkWTA_of_isDepthOne hd hl]
            exact (RankedTree.cons_mem_posVar_node_iff σ _ i.val []).mpr ⟨i.isLt, by simp⟩) =
            (hch_ex i).choose := hch_ρ i
        split_ifs with hfp
        · have hp_eq : p = (pOf i).1 := Option.some.inj (hfp.symm.trans (hpOf_fp i))
          subst hp_eq
          have h1 := (hch_ex i).choose_spec.choose_spec.2
          simpa only [hsub_i] using h1
        · have hbot : (sub' p hp₂).target = none := by
            have hv := hmk.2.1 p hp₂
            have hvar_eq := congrArg (fun x : Rule rk₂ (Option Q) ↦ x.lhs.varAt p) hrr
            rw [hvar_eq] at hv
            exact Option.some.inj (by simpa [homRuleOfSym, varAt_homLhs, hi, hfp] using hv.symm)
          have hrel : (p, (pOf i).1) ∈ r'.equiv := by
            rw [congrArg Rule.equiv hrr]
            have hpi_pos := (firstPosOfVar_eq_some_iff (h.mapSym σ) i (pOf i).1 (hpOf_fp i)).1
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨hp_u, hpi_pos⟩, hi.trans (hpOf_var i).symm⟩
          have hy_eq : (sub' p hp₂).yield = (sub' (pOf i).1 (pOf i).2).yield :=
            hmk.2.2.1 p hp₂ (pOf i).1 (pOf i).2 hrel
          have hy_i : h.eval (hch_ex i).choose.yield = (sub' (pOf i).1 (pOf i).2).yield := by
            rw [← yield_homRun A hWTA h hne (hch_ex i).choose (hch_ex i).choose_spec.choose,
              (hch_ex i).choose_spec.choose_spec.2]
          rw [hsub_i, hy_i, ← hy_eq]
          exact (WTAh.eq_sinkRun_of_target_eq_bot hEqR (hmk.2.2.2 p hp₂) hbot).symm
    · have h1 : (Rule.mkWTA δ (fun _ ↦ none) none).target = some q :=
        (congrArg Rule.target hδ).trans htg
      cases h1

/-- Over a nontrivial zero-sum free commutative semiring, if a `WTA` `A` avoids zero-divisors,
then its homomorphic-image `WTAh` `homImageWTAh A hWTA h hne` also avoids zero-divisors. -/
theorem avoidsZeroDivisors_homImageWTAh [Subsingleton (AddUnits S)] [Nontrivial S]
    [Finite Γ] [Fintype Δ] [DecidableEq Δ] [DecidableEq Q]
    (A : WTAh S rk₁ Q) (hWTA : A.IsWTA) (hzd : A.AvoidsZeroDivisors)
    (h : TreeHom rk₁ rk₂) (hne : h.IsNonerasing) (hnd : h.IsNondeleting) :
    (homImageWTAh A hWTA h hne).AvoidsZeroDivisors := by
  classical
  have : Fintype Γ := Fintype.ofFinite Γ
  rw [WTAh.avoidsZeroDivisors_iff]
  intro ϑ hval
  have hEqR := isEqRestricted_homImageWTAh A hWTA h hne
  cases htg : ϑ.target with
  | none =>
    rw [WTAh.eq_sinkRun_of_target_eq_bot hEqR hval htg, WTAh.runWeight_sinkRun hEqR]
    exact one_ne_zero
  | some q =>
    obtain ⟨ρ, hval_ρ, htg_ρ, hhom⟩ := exists_validRun_homRun_eq A hWTA h hne hnd ϑ q hval htg
    rw [runWeight_homImageWTAh_eq_sum_fiber A hWTA h hne hnd ϑ q hval htg]
    have hmem_fib : ρ ∈ homRunFiber A hWTA h hne q ϑ :=
      (mem_homRunFiber A hWTA h hne hnd q ϑ ρ).mpr
        ⟨hval_ρ, by rw [← yield_homRun A hWTA h hne ρ hval_ρ, hhom], htg_ρ, hhom⟩
    intro hzero
    have hsplit := Finset.add_sum_erase _ (fun ρ₀ ↦ A.runWeight ρ₀) hmem_fib
    rw [hzero] at hsplit
    exact (WTAh.avoidsZeroDivisors_iff A).mp hzd ρ hval_ρ (add_eq_zero.mp hsplit).1

/-- Existential form of Lemma `lm:WTAh for hom image` (`main.tex:483-487`). -/
theorem exists_eqRestricted_homImage [Finite Γ] [Finite Δ] [Finite Q]
    [DecidableEq Γ] [DecidableEq Δ] [DecidableEq Q]
    (A : WTAh S rk₁ Q) (hWTA : A.IsWTA)
    (h : TreeHom rk₁ rk₂) (hne : h.IsNonerasing) (hnd : h.IsNondeleting) :
    ∃ (Q' : Type z) (_ : Fintype Q') (_ : DecidableEq Q') (A' : WTAh S rk₂ Q') (bot : Q'),
      A'.IsEqRestricted bot ∧ A'.series = TreeHom.homImage h A.series := by
  have : Fintype Δ := Fintype.ofFinite Δ
  have : Fintype Q := Fintype.ofFinite Q
  exact ⟨Option Q, inferInstance, inferInstance, homImageWTAh A hWTA h hne, none,
    isEqRestricted_homImageWTAh A hWTA h hne, series_homImageWTAh A hWTA h hne hnd⟩

end HomImageWTAh

end Papers.arxiv_2309_02761
