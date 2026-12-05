module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Navaneetha Madaparambu Rajan, "A Study of
   Abstract Elementary Classes in the context of Graphs", arXiv:2311.09801,
   https://arxiv.org/abs/2311.09801. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09801.Defs
import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows
import Mathlib.Data.Finset.Sort
import Mathlib.SetTheory.Ordinal.FixedPoint

/-!
# Forbidden Induced Subgraph Classes `Forb(G)` (Section 4)

Formalizes Section 4 of Navaneetha Madaparambu Rajan, *A Study of Abstract Elementary Classes in
the context of Graphs* (`arXiv:2311.09801`, `main.tex:422–561`): Definition 4.1 & Remark 4.2;
Definition 4.3 & Propositions 4.4–4.5; Definition 4.6 & Examples 4.7–4.10 (including boundary
disproofs and exact-`n` counterexample); Remark 4.11 & Theorem 4.12 (literal first-order disproofs
and sharp quantifier-free repair via Ramsey's theorem). All declarations live in
`namespace Papers.arxiv_2311_09801`.
-/

namespace Papers.arxiv_2311_09801

public section

open SimpleGraph FirstOrder Cardinal Ordinal

universe u

/-! ## Definition 4.1 and Remark 4.2 (`main.tex:424–430`) -/

/-- Definition 4.1 (`main.tex:424–426`): `Forb F M` holds when `M` contains no induced subgraph
isomorphic to any member `F i` of the forbidden family `F`. -/
def Forb {ι : Type*} (F : ι → GraphModel.{u}) {V : Type u} (M : SimpleGraph V) : Prop :=
  ∀ i, IsEmpty ((F i).graph ↪g M)

/-- The induced-subgraph class `(Forb(F), ⊆)` of Definition 4.1. -/
def forbInducedClass {ι : Type*} (F : ι → GraphModel.{u}) : GraphClass.{u} := inducedClass (Forb F)

/-- Single-forbidden-graph specialization `Forb(G)` of Definition 4.1. -/
def ForbSingle (G : GraphModel.{u}) {V : Type u} (M : SimpleGraph V) : Prop :=
  IsEmpty (G.graph ↪g M)

@[simp] lemma forb_iff {ι : Type*} {F : ι → GraphModel.{u}} {V : Type u} {M : SimpleGraph V} :
    Forb F M ↔ ∀ i, IsEmpty ((F i).graph ↪g M) := by rfl

@[simp] lemma forbSingle_iff {G : GraphModel.{u}} {V : Type u} {M : SimpleGraph V} :
    ForbSingle G M ↔ IsEmpty (G.graph ↪g M) := by rfl

private lemma forb_of_emb {ι : Type*} {F : ι → GraphModel.{u}} {V W : Type u}
    {M : SimpleGraph V} {N : SimpleGraph W} (hN : Forb F N) (e : M ↪g N) : Forb F M :=
  fun i => ⟨fun f => (hN i).false (e.comp f)⟩

private lemma forbSingle_of_emb {G : GraphModel.{u}} {V W : Type u}
    {M : SimpleGraph V} {N : SimpleGraph W} (hN : ForbSingle G N) (e : M ↪g N) : ForbSingle G M :=
  ⟨fun f => hN.false (e.comp f)⟩

private lemma forb_of_card_lt {ι : Type*} {F : ι → GraphModel.{u}} {V : Type u}
    {M : SimpleGraph V} (h : ∀ i, #V < #(F i).V) : Forb F M :=
  fun i => ⟨fun e => not_le_of_gt (h i) (Cardinal.mk_le_of_injective e.injective)⟩

private lemma sum_walk_isLeft_eq {V₁ V₂ : Type u} {M₁ : SimpleGraph V₁} {M₂ : SimpleGraph V₂}
    {a b : V₁ ⊕ V₂} (w : (M₁ ⊕g M₂).Walk a b) : a.isLeft = b.isLeft := by
  induction w with
  | nil => rfl
  | @cons x y _ hxy _ ih =>
    exact (by cases x <;> cases y <;> simp at hxy ⊢ : x.isLeft = y.isLeft).trans ih

private def sumInlEmb {V₁ V₂ : Type u} (M₁ : SimpleGraph V₁) (M₂ : SimpleGraph V₂) :
    M₁ ↪g M₁ ⊕g M₂ := ⟨⟨Sum.inl, Sum.inl_injective⟩, by intro _ _; simp⟩

private def sumInrEmb {V₁ V₂ : Type u} (M₁ : SimpleGraph V₁) (M₂ : SimpleGraph V₂) :
    M₂ ↪g M₁ ⊕g M₂ := ⟨⟨Sum.inr, Sum.inr_injective⟩, by intro _ _; simp⟩

private noncomputable def factorEmbOfRange {V W₁ W₂ : Type u} {G : SimpleGraph V}
    {M₁ : SimpleGraph W₁} {M₂ : SimpleGraph W₂} (e : G ↪g M₂) (j : M₁ ↪g M₂)
    (h : ∀ v, ∃ u : W₁, e v = j u) : G ↪g M₁ where
  toFun v := (h v).choose
  inj' a b hab := e.injective (by dsimp only at hab; rw [(h a).choose_spec, (h b).choose_spec, hab])
  map_rel_iff' {a b} := by
    change M₁.Adj (h a).choose (h b).choose ↔ G.Adj a b
    rw [← j.map_rel_iff, ← (h a).choose_spec, ← (h b).choose_spec, e.map_rel_iff]

/-- Remark 4.2 (first part, `main.tex:428–430`): if every forbidden graph `F i` is connected,
then `(Forb(F), ⊆)` satisfies the Joint Embedding Property (witnessed by disjoint union). -/
theorem hasJEP_forb_connected {ι : Type*} {F : ι → GraphModel.{u}}
    (hconn : ∀ i, (F i).graph.Connected) : HasJEP (forbInducedClass F) := by
  rw [hasJEP_iff]; intro V₁ V₂ M₁ M₂ hM₁ hM₂
  have hM₁' : Forb F M₁ := inducedClass_mem.1 hM₁; have hM₂' : Forb F M₂ := inducedClass_mem.1 hM₂
  have hsum : Forb F (M₁ ⊕g M₂) := fun i => ⟨fun e => by
    obtain ⟨v₀⟩ := (hconn i).nonempty
    cases hv₀ : e v₀ with
    | inl _ =>
      refine (hM₁' i).false (factorEmbOfRange e (sumInlEmb M₁ M₂) fun v => ?_)
      obtain ⟨w⟩ := (hconn i) v₀ v; have hL := sum_walk_isLeft_eq (w.map e.toHom)
      cases hv : e v with | inl u => exact ⟨u, rfl⟩ | inr _ => simp [hv₀, hv] at hL
    | inr _ =>
      refine (hM₂' i).false (factorEmbOfRange e (sumInrEmb M₁ M₂) fun v => ?_)
      obtain ⟨w⟩ := (hconn i) v₀ v; have hL := sum_walk_isLeft_eq (w.map e.toHom)
      cases hv : e v with | inl _ => simp [hv₀, hv] at hL | inr u => exact ⟨u, rfl⟩⟩
  refine ⟨V₁ ⊕ V₂, M₁ ⊕g M₂,
    ⟨⟨sumInlEmb M₁ M₂, hM₁, inducedClass_mem.2 hsum,
      inducedClass_strong.2 ⟨forb_of_emb hsum (induceEmb _ _), hsum⟩⟩⟩,
    ⟨⟨sumInrEmb M₁ M₂, hM₂, inducedClass_mem.2 hsum,
      inducedClass_strong.2 ⟨forb_of_emb hsum (induceEmb _ _), hsum⟩⟩⟩⟩

private def p4Graph : SimpleGraph (ULift.{u} (Fin 4)) where
  Adj x y := x.down.val + 1 = y.down.val ∨ y.down.val + 1 = x.down.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by omega⟩

private lemma p4Graph_connected : (p4Graph.{u}).Connected := by
  refine { preconnected := fun x y => ?_, nonempty := ⟨⟨0⟩⟩ }
  have h0 : ∀ z : ULift.{u} (Fin 4), p4Graph.Reachable ⟨0⟩ z := by
    rintro ⟨⟨k, hk⟩⟩
    have h01 : p4Graph.Adj ⟨0⟩ ⟨1⟩ := Or.inl rfl; have h12 : p4Graph.Adj ⟨1⟩ ⟨2⟩ := Or.inl rfl
    have h23 : p4Graph.Adj ⟨2⟩ ⟨3⟩ := Or.inl rfl
    match k with
    | 0 => exact .refl _ | 1 => exact h01.reachable
    | 2 => exact h01.reachable.trans h12.reachable
    | 3 => exact (h01.reachable.trans h12.reachable).trans h23.reachable
  exact (h0 x).symm.trans (h0 y)

private lemma k3Graph_connected : (⊤ : SimpleGraph (ULift.{u} (Fin 3))).Connected :=
  { preconnected := fun x y => if h : x = y then h ▸ .refl _ else SimpleGraph.Adj.reachable h
    nonempty := ⟨⟨0⟩⟩ }

/-- Remark 4.2 (second part, `main.tex:428–430`): there exists a family of connected forbidden
graphs (namely `{K₃, P₄}`) for which `(Forb(F), ⊆)` fails the Amalgamation Property. -/
theorem exists_connected_not_hasAP_forb :
    ∃ F : Fin 2 → GraphModel.{u},
      (∀ i, (F i).graph.Connected) ∧ ¬ HasAP (forbInducedClass F) := by
  let F : Fin 2 → GraphModel.{u} :=
    ![⟨ULift.{u} (Fin 3), ⊤⟩, ⟨ULift.{u} (Fin 4), p4Graph.{u}⟩]
  refine ⟨F, fun i => by fin_cases i <;> first | exact k3Graph_connected | exact p4Graph_connected,
    ?_⟩
  intro hAP; rw [hasAP_iff] at hAP
  let M₀ : SimpleGraph (ULift.{u} (Fin 2)) := ⊥
  let M₁ : SimpleGraph (ULift.{u} (Fin 3)) :=
    { Adj := fun x y => (x.down = 2 ∧ y.down ≠ 2) ∨ (y.down = 2 ∧ x.down ≠ 2)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩ }
  let M₂ : SimpleGraph (ULift.{u} (Fin 3)) :=
    { Adj := fun x y => (x.down = 0 ∧ y.down = 2) ∨ (x.down = 2 ∧ y.down = 0)
      symm := ⟨fun _ _ h => h.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩)⟩
      loopless := ⟨fun _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1] at h2⟩ }
  have hM₀ : Forb F M₀ := fun i => ⟨fun e => by
    fin_cases i
    · exact e.map_rel_iff.2 (by simp [F] : (F 0).graph.Adj ⟨0⟩ ⟨1⟩)
    · exact e.map_rel_iff.2 (Or.inl rfl : (F 1).graph.Adj ⟨0⟩ ⟨1⟩)⟩
  have hForb3 : ∀ {M : SimpleGraph (ULift.{u} (Fin 3))}, ¬ M.Adj ⟨0⟩ ⟨1⟩ → Forb F M := by
    intro M hna i; fin_cases i
    · refine ⟨fun e => ?_⟩
      have hbij := Finite.injective_iff_bijective.1
        (fun (_ _ : Fin 3) h => congrArg ULift.down (e.injective (ULift.ext h)))
      obtain ⟨a, ha⟩ := hbij.2 0; obtain ⟨b, hb⟩ := hbij.2 1; dsimp only at ha hb
      have hab : (⟨a⟩ : ULift.{u} (Fin 3)) ≠ ⟨b⟩ := fun h => by
        have h' := congrArg (fun x => (e x).down) h; rw [ha, hb] at h'; exact absurd h' (by decide)
      have hadj : M.Adj (e ⟨a⟩) (e ⟨b⟩) := e.map_rel_iff.2 hab
      rw [ULift.ext ha, ULift.ext hb] at hadj; exact hna hadj
    · refine ⟨fun e => ?_⟩
      have hcard := Fintype.card_le_of_injective (fun x : Fin 4 => (e ⟨x⟩).down)
        (fun _ _ h => congrArg ULift.down (e.injective (ULift.ext h)))
      simp at hcard
  let mkSE : ∀ {M : SimpleGraph (ULift.{u} (Fin 3))}, ¬ M.Adj ⟨0⟩ ⟨1⟩ →
      StrongEmb (forbInducedClass F) M₀ M := fun {M} hna =>
    have hM := hForb3 hna
    ⟨{ toFun := fun x => ⟨x.down.castSucc⟩
       inj' := fun _ _ h => ULift.ext (Fin.castSucc_injective 2 (congrArg ULift.down h))
       map_rel_iff' := fun {a b} => by
         have hna' : ¬ M.Adj ⟨1⟩ ⟨0⟩ := fun h => hna h.symm
         rcases a with ⟨a⟩; rcases b with ⟨b⟩
         fin_cases a <;> fin_cases b <;> simp [M₀, Fin.castSucc, hna, hna'] },
     inducedClass_mem.2 hM₀, inducedClass_mem.2 hM,
     inducedClass_strong.2 ⟨forb_of_emb hM (induceEmb _ _), hM⟩⟩
  obtain ⟨V₃, M₃, f₁, f₂, hcomm⟩ := hAP (mkSE (M := M₁) (by decide)) (mkSE (M := M₂) (by decide))
  let g₁ := f₁.toEmbedding; let g₂ := f₂.toEmbedding
  let a := g₁ ⟨0⟩; let b := g₁ ⟨1⟩; let c := g₁ ⟨2⟩; let d := g₂ ⟨2⟩
  have ha : g₂ ⟨0⟩ = a := (hcomm ⟨0⟩).symm; have hb : g₂ ⟨1⟩ = b := (hcomm ⟨1⟩).symm
  have hab : a ≠ b := fun h => absurd (g₁.injective h) (by decide)
  have hac : a ≠ c := fun h => absurd (g₁.injective h) (by decide)
  have hbc : b ≠ c := fun h => absurd (g₁.injective h) (by decide)
  have had : a ≠ d := fun h => absurd (g₂.injective (ha.trans h)) (by decide)
  have hbd : b ≠ d := fun h => absurd (g₂.injective (hb.trans h)) (by decide)
  have h_ac : M₃.Adj a c := g₁.map_rel_iff.2 (by decide)
  have h_bc : M₃.Adj b c := g₁.map_rel_iff.2 (by decide)
  have h_nab : ¬ M₃.Adj a b := fun h => absurd (g₁.map_rel_iff.1 h) (by decide)
  have h_ad : M₃.Adj a d := ha ▸ g₂.map_rel_iff.2 (by decide)
  have h_nbd : ¬ M₃.Adj b d := fun h => absurd (g₂.map_rel_iff.1 (hb.symm ▸ h)) (by decide)
  have hcd : c ≠ d := fun h => h_nbd (h ▸ h_bc)
  have h_nba : ¬ M₃.Adj b a := fun h => h_nab h.symm
  have h_ndb : ¬ M₃.Adj d b := fun h => h_nbd h.symm
  by_cases h_cd : M₃.Adj c d
  · refine (inducedClass_mem.1 f₁.mem_cod 0).false
      { toFun := fun x => match x.down with | 0 => a | 1 => c | 2 => d
        inj' := fun ⟨x⟩ ⟨y⟩ h => by
          fin_cases x <;> fin_cases y <;> dsimp only at h ⊢ <;>
            simp [hac, had, hcd, hac.symm, had.symm, hcd.symm] at h ⊢
        map_rel_iff' := fun {x y} => by
          rcases x with ⟨x⟩; rcases y with ⟨y⟩
          change M₃.Adj (match x with | 0 => a | 1 => c | 2 => d)
            (match y with | 0 => a | 1 => c | 2 => d) ↔ _
          fin_cases x <;> fin_cases y <;>
            simp [F, h_ac, h_ac.symm, h_ad, h_ad.symm, h_cd, h_cd.symm] }
  · have h_ndc : ¬ M₃.Adj d c := fun h => h_cd h.symm
    refine (inducedClass_mem.1 f₁.mem_cod 1).false
      { toFun := fun x => match x.down with | 0 => d | 1 => a | 2 => c | 3 => b
        inj' := fun ⟨x⟩ ⟨y⟩ h => by
          fin_cases x <;> fin_cases y <;> dsimp only at h ⊢ <;>
            simp [had, hac, hab, hcd, hbd, hbc, had.symm, hac.symm, hab.symm, hcd.symm, hbd.symm,
              hbc.symm] at h ⊢
        map_rel_iff' := fun {x y} => by
          rcases x with ⟨x⟩; rcases y with ⟨y⟩
          change M₃.Adj (match x with | 0 => d | 1 => a | 2 => c | 3 => b)
            (match y with | 0 => d | 1 => a | 2 => c | 3 => b) ↔ p4Graph.{u}.Adj ⟨x⟩ ⟨y⟩
          fin_cases x <;> fin_cases y <;>
            simp [p4Graph, h_ad, h_ad.symm, h_ac, h_ac.symm, h_bc, h_bc.symm,
              h_nab, h_nba, h_nbd, h_ndb, h_cd, h_ndc] }

/-! ## Definition 4.3, Proposition 4.4, and Proposition 4.5 (`main.tex:434–457`) -/

/-- Definition 4.3 (`main.tex:434–437`): `ForbStrong F lam N S` holds when `N[S]` and `N` both
belong to `Forb F`, and no embedding `h : (F i)[A] ↪g N[S]` with `|A| ≥ lam i` can be strictly
extended into `N` by adding a vertex from `N \ S`. -/
def ForbStrong {ι : Type*} (F : ι → GraphModel.{u}) (lam : ι → Cardinal.{u})
    {V : Type u} (N : SimpleGraph V) (S : Set V) : Prop :=
  Forb F (N.induce S) ∧ Forb F N ∧
    ∀ (i : ι) (A : Set (F i).V), lam i ≤ #A →
      ∀ (h : (F i).graph.induce A ↪g N.induce S),
        ¬ ∃ (A' : Set (F i).V) (hA : A ⊂ A') (h' : (F i).graph.induce A' ↪g N),
          (∀ a : A, h' ⟨a.1, hA.1 a.2⟩ = (h a).1) ∧ ∃ a' : A', h' a' ∉ S

/-- The class `(Forb(F), ⪯)` of Definition 4.3. -/
def forbStrongClass {ι : Type*} (F : ι → GraphModel.{u}) (lam : ι → Cardinal.{u}) :
    GraphClass.{u} := ⟨Forb F, ForbStrong F lam⟩

@[simp] lemma forbStrongClass_mem {ι : Type*} {F : ι → GraphModel.{u}} {lam : ι → Cardinal.{u}}
    {V : Type u} {M : SimpleGraph V} : (forbStrongClass F lam).mem M ↔ Forb F M := by rfl

@[simp] lemma forbStrongClass_strong {ι : Type*} {F : ι → GraphModel.{u}} {lam : ι → Cardinal.{u}}
    {V : Type u} {N : SimpleGraph V} {S : Set V} :
    (forbStrongClass F lam).strong N S ↔ ForbStrong F lam N S := by rfl

private lemma card_iUnion_le_of_monotone_lt {α ι : Type u} [LinearOrder ι]
    (G : ι → Set α) (hmono : Monotone G) (lam : Cardinal.{u}) (hlt : ∀ i, #(G i) < lam) :
    #(⋃ i, G i) ≤ lam := by
  by_cases hfin : lam < ℵ₀
  · rcases Cardinal.lt_aleph0.1 hfin with ⟨n, rfl⟩
    by_contra hgt; have hle : (n : Cardinal.{u}) ≤ #(⋃ i, G i) := le_of_not_ge hgt
    have hn0 : 0 < n := by
      cases n with
      | zero =>
        by_cases hne : Nonempty ι
        · exact absurd (hlt hne.some) (not_lt_of_ge zero_le)
        · let _ : IsEmpty ι := not_nonempty_iff.1 hne
          rw [Set.iUnion_of_empty G] at hgt; exact False.elim (hgt (by simp))
      | succ k => exact Nat.succ_pos k
    rcases (Cardinal.le_def _ _).1
      (by simpa using hle : #(ULift.{u} (Fin n)) ≤ #(⋃ i, G i)) with ⟨f⟩
    choose idx hidx using fun k : Fin n => Set.mem_iUnion.1 (f ⟨k⟩).2
    let i₀ := (Finset.univ.image idx).max'
      (Finset.Nonempty.image ⟨⟨0, hn0⟩, Finset.mem_univ _⟩ idx)
    let f' : ULift.{u} (Fin n) ↪ G i₀ :=
      ⟨fun k => ⟨(f k).1, hmono (Finset.le_max' _ _
        (Finset.mem_image_of_mem idx (Finset.mem_univ k.down))) (hidx k.down)⟩,
        fun _ _ hab => f.injective (Subtype.ext (congrArg (Subtype.val : G i₀ → α) hab))⟩
    exact not_lt_of_ge (by simpa using Cardinal.mk_le_of_injective f'.injective) (hlt i₀)
  · have hinf : ℵ₀ ≤ lam := le_of_not_gt hfin
    by_contra hgt; have hle : lam ≤ #(⋃ i, G i) := le_of_not_ge hgt
    by_cases hcof : ∃ J : Set ι, #J ≤ lam ∧ ∀ i : ι, ∃ j ∈ J, i ≤ j
    · rcases hcof with ⟨J, hJcard, hJcof⟩
      have hunion : (⋃ i, G i) = ⋃ j : J, G j.1 := by
        ext x; simp only [Set.mem_iUnion]
        exact ⟨fun ⟨i, hi⟩ => let ⟨j, hj, hij⟩ := hJcof i; ⟨⟨j, hj⟩, hmono hij hi⟩,
          fun ⟨⟨j, _⟩, hj⟩ => ⟨j, hj⟩⟩
      exact hgt <| by
        rw [hunion]
        calc #(⋃ j : J, G j.1) ≤ Cardinal.sum (fun j : J => #(G j.1)) :=
              Cardinal.mk_iUnion_le_sum_mk
          _ ≤ #J * ⨆ j : J, #(G j.1) := Cardinal.sum_le_mk_mul_iSup _
          _ ≤ lam * lam := mul_le_mul' hJcard (ciSup_le' fun j => (hlt j.1).le)
          _ = lam := Cardinal.mul_eq_self hinf
    · push Not at hcof
      rcases (Cardinal.le_def _ _).1
        (by simpa [Cardinal.mk_out] using hle : #lam.out ≤ #(⋃ i, G i)) with ⟨f⟩
      choose idx hidx using fun b : lam.out => Set.mem_iUnion.1 (f b).2
      rcases hcof (Set.range idx)
        (Cardinal.mk_range_le.trans (Cardinal.mk_out lam).le) with ⟨i₀, hi₀⟩
      let f' : lam.out ↪ G i₀ :=
        ⟨fun b => ⟨(f b).1, hmono (le_of_lt (hi₀ (idx b) ⟨b, rfl⟩)) (hidx b)⟩,
          fun _ _ hab => f.injective (Subtype.ext (congrArg (Subtype.val : G i₀ → α) hab))⟩
      exact not_lt_of_ge ((Cardinal.mk_out lam).symm.le.trans
        (Cardinal.mk_le_of_injective f'.injective)) (hlt i₀)

/-- Proposition 4.4 (`main.tex:440–450`): if `lam i < |F i|` for every `i`, then
`(Forb(F), ⪯)` satisfies the Tarski–Vaught union axiom. -/
theorem tarskiVaughtUnion_forbStrongClass {ι : Type*} {F : ι → GraphModel.{u}}
    {lam : ι → Cardinal.{u}} (hlam : ∀ i, lam i < #(F i).V) :
    TarskiVaughtUnion (forbStrongClass F lam) := by
  rw [tarskiVaughtUnion_iff]; intro ι' _ _ _ C
  have no_step : ∀ {j k : ι'} (hjk : j ≤ k) {i : ι} {A : Set (F i).V} (hA : lam i ≤ #A)
      (gA : (F i).graph.induce A ↪g (chainUnionGraph C).induce (Set.range (chainUnionOf C j)))
      (v₀ : (F i).V) (hv₀ : v₀ ∉ A)
      (g' : (F i).graph.induce (insert v₀ A) ↪g chainUnionGraph C)
      (hext : ∀ a : A, g' ⟨a.1, Set.mem_insert_of_mem v₀ a.2⟩ = (gA a).1)
      (hv₀k : g' ⟨v₀, Set.mem_insert v₀ A⟩ ∈ Set.range (chainUnionOf C k))
      (hv₀out : g' ⟨v₀, Set.mem_insert v₀ A⟩ ∉ Set.range (chainUnionOf C j)), False := by
    intro j k hjk i A hA gA v₀ hv₀ g' hext hv₀k hv₀out
    have hmem_k : ∀ v (hv : v ∈ insert v₀ A), g' ⟨v, hv⟩ ∈ Set.range (chainUnionOf C k) := by
      intro v hv; rcases hv with rfl | hv
      · exact hv₀k
      · rcases (gA ⟨v, hv⟩).2 with ⟨x, hx⟩
        exact ⟨C.trans hjk x, by rw [chainUnionOf_trans, hx, ← hext ⟨v, hv⟩]⟩
    let h_j : (F i).graph.induce A ↪g (C.models k).graph.induce (Set.range (C.trans hjk)) :=
      { toFun := fun a => ⟨C.trans hjk (gA a).2.choose, ⟨(gA a).2.choose, rfl⟩⟩
        inj' := fun a b hab => gA.injective (Subtype.ext (by
          have heq := (C.trans hjk).injective (congrArg Subtype.val hab)
          rw [← (gA a).2.choose_spec, ← (gA b).2.choose_spec, heq]))
        map_rel_iff' := fun {a b} => by
          change (C.models k).graph.Adj
            (C.trans hjk (gA a).2.choose) (C.trans hjk (gA b).2.choose) ↔ _
          rw [(C.trans hjk).map_rel_iff, ← (chainUnionOf C j).map_rel_iff,
            (gA a).2.choose_spec, (gA b).2.choose_spec]; exact gA.map_rel_iff }
    let h_k : (F i).graph.induce (insert v₀ A) ↪g (C.models k).graph :=
      { toFun := fun a => (hmem_k a.1 a.2).choose
        inj' := fun a b hab => g'.injective (by
          have h' := congrArg (chainUnionOf C k) hab; dsimp only at h'
          rw [(hmem_k a.1 a.2).choose_spec, (hmem_k b.1 b.2).choose_spec] at h'; exact h')
        map_rel_iff' := fun {a b} => by
          change (C.models k).graph.Adj (hmem_k a.1 a.2).choose (hmem_k b.1 b.2).choose ↔ _
          rw [← (chainUnionOf C k).map_rel_iff,
            (hmem_k a.1 a.2).choose_spec, (hmem_k b.1 b.2).choose_spec, g'.map_rel_iff] }
    exact (C.trans_strong hjk).2.2 i A hA h_j
      ⟨insert v₀ A, Set.ssubset_insert hv₀, h_k, fun a => (chainUnionOf C k).injective (by
        change chainUnionOf C k (hmem_k a.1 _).choose =
          chainUnionOf C k (C.trans hjk (gA a).2.choose)
        rw [(hmem_k a.1 _).choose_spec, chainUnionOf_trans, (gA a).2.choose_spec, hext a]),
      ⟨v₀, Set.mem_insert v₀ A⟩, fun ⟨x, hx⟩ => hv₀out ⟨x, by
        rw [← chainUnionOf_trans C hjk x, hx]; exact (hmem_k v₀ (Set.mem_insert _ _)).choose_spec⟩⟩
  have hmem : Forb F (chainUnionGraph C) := fun i => ⟨fun h => by
    let G : ι' → Set (F i).V := fun j => {v | h v ∈ Set.range (chainUnionOf C j)}
    have hmono : Monotone G := fun j k hjk v ⟨x, hx⟩ =>
      ⟨C.trans hjk x, (chainUnionOf_trans C hjk x).trans hx⟩
    have hunion : (⋃ j, G j) = Set.univ := by
      ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      rcases exists_chainUnionOf C (h v) with ⟨j, x, hx⟩; exact ⟨j, x, hx⟩
    by_cases hsmall : ∀ j, #(G j) < lam i
    · have hle := card_iUnion_le_of_monotone_lt G hmono (lam i) hsmall
      rw [hunion, Cardinal.mk_univ] at hle; exact not_le_of_gt (hlam i) hle
    · push Not at hsmall; rcases hsmall with ⟨j, hj⟩
      have hall : G j = Set.univ := by
        by_contra hne
        have hex : ∃ v₀, v₀ ∉ G j := by
          by_contra hall'; push Not at hall'; exact hne (Set.eq_univ_of_forall hall')
        rcases hex with ⟨v₀, hv₀⟩; rcases exists_chainUnionOf C (h v₀) with ⟨k, y₀, hy₀⟩
        have hjk : j ≤ k := by
          by_contra hkj
          exact hv₀ ⟨C.trans (lt_of_not_ge hkj).le y₀,
            (chainUnionOf_trans C (lt_of_not_ge hkj).le y₀).trans hy₀⟩
        exact no_step hjk hj
          ⟨⟨fun a => ⟨h a.1, a.2⟩,
            fun _ _ hab => Subtype.ext (h.injective (congrArg Subtype.val hab))⟩,
            fun {_ _} => h.map_rel_iff⟩
          v₀ hv₀ (h.comp (induceEmb _ _))
          (fun a => by change h (induceEmb _ _ _) = h a.1; rw [induceEmb_apply])
          (by change h (induceEmb _ _ _) ∈ _; rw [induceEmb_apply]; exact ⟨y₀, hy₀⟩)
          (by change h (induceEmb _ _ _) ∉ _; rw [induceEmb_apply]; exact hv₀)
      refine (C.mem_models j i).false (factorEmbOfRange h (chainUnionOf C j) fun v => ?_)
      have : v ∈ G j := by rw [hall]; trivial
      rcases this with ⟨x, hx⟩; exact ⟨x, hx.symm⟩⟩
  refine ⟨hmem, forb_of_emb hmem (induceEmb _ _), hmem, ?_⟩
  rintro i A hAcard h ⟨A', hA, h', hext, ⟨v₀, hv₀A'⟩, hv₀out⟩
  have hv₀notA : v₀ ∉ A := fun hv₀A => hv₀out (hext ⟨v₀, hv₀A⟩ ▸ (h ⟨v₀, hv₀A⟩).2)
  rcases exists_chainUnionOf C (h' ⟨v₀, hv₀A'⟩) with ⟨k, y₀, hy₀⟩
  have hsub : insert v₀ A ⊆ A' := Set.insert_subset hv₀A' hA.1
  exact no_step (chainMinIdx_le k) hAcard h v₀ hv₀notA
    (h'.comp ⟨⟨Set.inclusion hsub, Set.inclusion_injective hsub⟩, Iff.rfl⟩)
    (fun a => hext a) ⟨y₀, hy₀⟩ hv₀out

private lemma mk_Iio_eq_card_toOrd {κ : Cardinal.{u}} (α : κ.ord.ToType) :
    #(Set.Iio α) = α.toOrd.1.card := by
  let e : Set.Iio α ≃ α.toOrd.1.ToType :=
    Equiv.ofBijective
      (fun x => Ordinal.ToType.mk ⟨x.1.toOrd.1, (Ordinal.ToType.mk.symm.lt_iff_lt).2
        (show x.1 < α from x.2)⟩)
      ⟨fun a b h => by
        dsimp only at h
        have h' := congrArg Subtype.val (Ordinal.ToType.mk.injective h)
        exact Subtype.ext (Ordinal.ToType.mk.symm.injective (Subtype.ext h')),
       fun y => by
        let z := Ordinal.ToType.mk.symm y
        have hz : z.1 < κ.ord := (Set.mem_Iio.1 z.2).trans (Set.mem_Iio.1 α.toOrd.2)
        refine ⟨⟨Ordinal.ToType.mk ⟨z.1, hz⟩, (Ordinal.ToType.mk.symm.lt_iff_lt).1 (by
          change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨z.1, hz⟩)).1 < α.toOrd.1
          rw [OrderIso.symm_apply_apply]; exact z.2)⟩, ?_⟩
        change Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨z.1, hz⟩)).1, _⟩ = y
        simp only [OrderIso.symm_apply_apply]; exact Ordinal.ToType.mk.apply_symm_apply y⟩
  rw [Cardinal.mk_congr e, Cardinal.mk_toType]

private lemma mk_Iio_lt_card_ord {κ : Cardinal.{u}} (α : κ.ord.ToType) : #(Set.Iio α) < κ := by
  rw [mk_Iio_eq_card_toOrd]; exact Cardinal.lt_ord.1 α.toOrd.2

private lemma exists_gt_of_aleph0_le {κ : Cardinal.{u}} (hinf : ℵ₀ ≤ κ) (α : κ.ord.ToType) :
    ∃ β : κ.ord.ToType, α < β := by
  refine ⟨Ordinal.ToType.mk
    ⟨Order.succ α.toOrd.1, (Cardinal.isSuccLimit_ord hinf).succ_lt α.toOrd.2⟩, ?_⟩
  rw [← Ordinal.ToType.mk.symm.lt_iff_lt, OrderIso.symm_apply_apply]
  exact Order.lt_succ α.toOrd.1

/-- Proposition 4.5 (`main.tex:452–457`): if `F` is nonempty and every `lam i` is infinite with
`lam i < |F i|`, then `(Forb(F), ⪯)` fails Smoothness. -/
theorem not_smoothness_forbStrongClass {ι : Type*} [Nonempty ι] {F : ι → GraphModel.{u}}
    {lam : ι → Cardinal.{u}} (hinf : ∀ i, ℵ₀ ≤ lam i) (hlt : ∀ i, lam i < #(F i).V) :
    ¬ Smoothness (forbStrongClass F lam) := by
  intro hSmooth; rw [smoothness_iff] at hSmooth
  let κ : Cardinal.{u} := WellFounded.min wellFounded_lt (Set.range lam) (Set.range_nonempty lam)
  rcases WellFounded.min_mem wellFounded_lt (Set.range lam) (Set.range_nonempty lam) with ⟨i₀, hi₀⟩
  have hκ_le : ∀ i, κ ≤ lam i := fun i =>
    le_of_not_gt (WellFounded.not_lt_min wellFounded_lt (Set.range lam) ⟨i, rfl⟩)
  have hκ_inf : ℵ₀ ≤ κ := by dsimp only [κ]; rw [← hi₀]; exact hinf i₀
  have hκ_lt : ∀ i, κ < #(F i).V := fun i => lt_of_le_of_lt (hκ_le i) (hlt i)
  let ι' : Type u := κ.ord.ToType; have hmk_ι' : #ι' = κ := by simp [ι', Cardinal.mk_toType]
  have _ : Nonempty ι' :=
    ⟨Ordinal.ToType.mk ⟨0, Cardinal.ord_pos.2 (lt_of_lt_of_le Cardinal.aleph0_pos hκ_inf)⟩⟩
  rcases (Cardinal.le_def _ _).1 (hmk_ι'.le.trans (hκ_lt i₀).le : #ι' ≤ #(F i₀).V) with ⟨e⟩
  have hex_extra : ∃ v : (F i₀).V, v ∉ Set.range e := by
    by_contra hall; push Not at hall
    have hcard : #(F i₀).V = κ := by
      rw [← Cardinal.mk_univ, ← Set.eq_univ_of_forall hall,
        Cardinal.mk_range_eq e e.injective, hmk_ι']
    exact (ne_of_lt (hκ_lt i₀)) hcard.symm
  rcases hex_extra with ⟨v_extra, hv_extra⟩
  let Gminus : Set (F i₀).V := Set.range e; let Nset : Set (F i₀).V := insert v_extra Gminus
  have hNset_lt : ∀ i, #Nset < #(F i).V := fun i => lt_of_le_of_lt (by
    calc #Nset ≤ #Gminus + 1 := by simpa [Nset] using Cardinal.mk_insert_le
      _ = κ + 1 := by rw [Cardinal.mk_range_eq e e.injective, hmk_ι']
      _ = κ := Cardinal.add_one_eq hκ_inf) (hκ_lt i)
  let N : SimpleGraph Nset := (F i₀).graph.induce Nset
  have hN_forb : Forb F N := forb_of_card_lt hNset_lt
  let S : ι' → Set Nset := fun α => {x : Nset | ∃ β < α, e β = x.1}
  have hmono : Monotone S := fun _ _ hαβ _ ⟨γ, hγα, hγx⟩ => ⟨γ, lt_of_lt_of_le hγα hαβ, hγx⟩
  have hS_lt : ∀ α : ι', #(S α) < κ := fun α =>
    lt_of_le_of_lt (Cardinal.mk_le_of_injective
      (f := fun x : S α => (⟨x.2.choose, x.2.choose_spec.1⟩ : Set.Iio α)) fun a b hab => by
        have h' : a.2.choose = b.2.choose := congrArg Subtype.val hab
        apply Subtype.ext; apply Subtype.ext; rw [← a.2.choose_spec.2, ← b.2.choose_spec.2, h'])
      (mk_Iio_lt_card_ord α)
  have hmem : ∀ α : ι', Forb F (N.induce (S α)) := fun α => forb_of_emb hN_forb (induceEmb N (S α))
  let C : GraphChain (forbStrongClass F lam) ι' :=
    { models := fun α => ⟨S α, N.induce (S α)⟩
      mem_models := hmem
      trans := fun hij => ⟨⟨Set.inclusion (hmono hij), Set.inclusion_injective _⟩, Iff.rfl⟩
      trans_refl := fun _ _ => rfl, trans_comp := fun _ _ _ => rfl
      trans_strong := fun {α β} hij =>
        ⟨forb_of_emb (hmem β) (induceEmb _ _), hmem β, fun i A hAcard h _ => by
          have hA_le : #A ≤ #(S α) := le_trans (Cardinal.mk_le_of_injective h.injective)
            (Cardinal.mk_le_of_injective
              (f := fun x : Set.range (Set.inclusion (hmono hij)) => x.2.choose) fun a b hab => by
                dsimp only at hab
                exact Subtype.ext (by rw [← a.2.choose_spec, ← b.2.choose_spec, hab]))
          exact not_lt_of_ge (le_trans (hκ_le i) (le_trans hAcard hA_le)) (hS_lt α)⟩
      continuous := fun α hlim ⟨v, γ, hγα, hγv⟩ =>
        let ⟨β, hγβ, hβα⟩ := hlim.lt_iff_nonempty_Ioo.1 hγα; ⟨β, hβα, ⟨v, γ, hγβ, hγv⟩, rfl⟩ }
  let gEmb := fun α => induceEmb N (S α)
  have hcompat : ∀ {α β : ι'} (hij : α ≤ β) (x : (C.models α).V),
      gEmb β (C.trans hij x) = gEmb α x := fun _ _ => by
    dsimp only [gEmb]; rw [induceEmb_apply, induceEmb_apply]; rfl
  have hSmoothRes := hSmooth C gEmb hcompat hN_forb fun α => by
    rw [range_induceEmb]
    exact ⟨hmem α, hN_forb, fun i _ hAcard h _ =>
      not_lt_of_ge (le_trans (hκ_le i) (le_trans hAcard (Cardinal.mk_le_of_injective h.injective)))
        (hS_lt α)⟩
  have hrange : Set.range (chainUnionLift C gEmb hcompat) = ⋃ α : ι', S α := by
    rw [range_chainUnionLift]; congr 1; funext α; exact range_induceEmb N (S α)
  have hunion_eq : (⋃ α : ι', S α) = {x : Nset | x.1 ∈ Gminus} := by
    ext ⟨v, hv⟩; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, β, _, hβv⟩ => ⟨β, hβv⟩,
      fun ⟨β, hβv⟩ => let ⟨α, hβα⟩ := exists_gt_of_aleph0_le hκ_inf β; ⟨α, β, hβα, hβv⟩⟩
  rw [hrange, hunion_eq] at hSmoothRes
  have hss : Gminus ⊂ Nset := Set.ssubset_insert hv_extra
  exact hSmoothRes.2.2 i₀ Gminus (by rw [hi₀, Cardinal.mk_range_eq e e.injective, hmk_ι'])
    ⟨⟨fun a => ⟨⟨a.1, hss.1 a.2⟩, a.2⟩, fun _ _ hab => Subtype.ext (congrArg (fun z => z.1.1) hab)⟩,
      Iff.rfl⟩
    ⟨Nset, hss, ⟨(Equiv.refl Nset).toEmbedding, Iff.rfl⟩, fun _ => rfl,
      ⟨v_extra, Set.mem_insert v_extra Gminus⟩, hv_extra⟩

/-! ## Definition 4.6 and Example 4.7 (`main.tex:470–480`) -/

/-- Definition 4.6 (`main.tex:470–475`): the number of elements of `G` in `M`, defined as the
supremum of cardinalities of induced subgraphs of `G` that embed into `M`. -/
noncomputable def numElems {V W : Type u} (G : SimpleGraph V) (M : SimpleGraph W) :
    Cardinal.{u} :=
  ⨆ (S : {S : Set V // Nonempty (G.induce S ↪g M)}), #S.1

private lemma numElems_le_right {V W : Type u} (G : SimpleGraph V) (M : SimpleGraph W) :
    numElems G M ≤ #W := ciSup_le' fun ⟨_, ⟨e⟩⟩ => Cardinal.mk_le_of_injective e.injective

private lemma card_le_numElems {V W : Type u} {G : SimpleGraph V} {M : SimpleGraph W}
    {S : Set V} (h : Nonempty (G.induce S ↪g M)) : #S ≤ numElems G M :=
  le_ciSup (f := fun T : {T : Set V // Nonempty (G.induce T ↪g M)} => #T.1)
    ⟨#W, by rintro _ ⟨⟨_, ⟨e⟩⟩, rfl⟩; exact Cardinal.mk_le_of_injective e.injective⟩ ⟨S, h⟩

private lemma numElems_congr_right {V W₁ W₂ : Type u} (G : SimpleGraph V)
    {M₁ : SimpleGraph W₁} {M₂ : SimpleGraph W₂} (e : M₁ ≃g M₂) : numElems G M₁ = numElems G M₂ :=
  le_antisymm (ciSup_le' fun ⟨_, ⟨f⟩⟩ => card_le_numElems ⟨e.toEmbedding.comp f⟩)
    (ciSup_le' fun ⟨_, ⟨f⟩⟩ => card_le_numElems ⟨e.symm.toEmbedding.comp f⟩)

private def induceInduceIso {V : Type u} (N : SimpleGraph V) {S T : Set V} (hST : S ⊆ T) :
    (N.induce T).induce {x : T | (x : V) ∈ S} ≃g N.induce S :=
  ⟨⟨fun x => ⟨x.1.1, x.2⟩, fun y => ⟨⟨y.1, hST y.2⟩, y.2⟩, fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩

/-- The graph class `(Forb(G), ⪯)` of Example 4.7 where `M ⪯ N` requires `M` and `N` to have the
same number of elements of `G`. -/
def eqNumElemsClass {V₀ : Type u} (G : SimpleGraph V₀) : GraphClass.{u} :=
  ⟨ForbSingle ⟨V₀, G⟩, fun N S =>
    ForbSingle ⟨V₀, G⟩ (N.induce S) ∧ ForbSingle ⟨V₀, G⟩ N ∧ numElems G (N.induce S) = numElems G N⟩

/-- Example 4.7 (`main.tex:478–480`): for infinite `lam` and the edgeless graph `G` on `lam⁺`
vertices, `eqNumElemsClass G` fails the Tarski–Vaught union axiom. -/
theorem not_tarskiVaughtUnion_eqNumElemsClass {lam : Cardinal.{u}} (hinf : ℵ₀ ≤ lam) :
    ¬ TarskiVaughtUnion (eqNumElemsClass (⊥ : SimpleGraph (Order.succ lam).ord.ToType)) := by
  intro hTV; rw [tarskiVaughtUnion_iff] at hTV
  let V : Type u := (Order.succ lam).ord.ToType; let G : SimpleGraph V := ⊥
  have hlt_ord : lam.ord < (Order.succ lam).ord := Cardinal.ord_lt_ord.2 (Order.lt_succ lam)
  let α₀ : V := Ordinal.ToType.mk ⟨lam.ord, hlt_ord⟩; have _ : Nonempty V := ⟨α₀⟩
  have hcard_Iio_α₀ : #(Set.Iio α₀) = lam := by
    rw [mk_Iio_eq_card_toOrd]
    change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨lam.ord, hlt_ord⟩)).1.card = lam; simp
  let S : V → Set V := fun α => Set.Iio (max α₀ α)
  have hmono : Monotone S := fun _ _ h => Set.Iio_subset_Iio (max_le_max_left α₀ h)
  have hS_card : ∀ α : V, #(S α) = lam := fun α =>
    le_antisymm (Order.lt_succ_iff.1 (mk_Iio_lt_card_ord (max α₀ α)))
      (hcard_Iio_α₀ ▸ Cardinal.mk_le_mk_of_subset (Set.Iio_subset_Iio (le_max_left α₀ α)))
  have hmem : ∀ α : V, ForbSingle ⟨V, G⟩ (G.induce (S α)) := fun α => ⟨fun f => by
    have hle := Cardinal.mk_le_of_injective f.injective
    rw [show #V = Order.succ lam by simp [V, Cardinal.mk_toType], hS_card α] at hle
    exact not_le_of_gt (Order.lt_succ lam) hle⟩
  have hnum : ∀ α : V, numElems G (G.induce (S α)) = lam := fun α =>
    le_antisymm ((numElems_le_right G (G.induce (S α))).trans (hS_card α).le)
      (hS_card α ▸ card_le_numElems ⟨SimpleGraph.Embedding.refl⟩)
  have hstrong : ∀ {α β : V}, α ≤ β →
      (eqNumElemsClass G).strong (G.induce (S β)) {x : S β | (x : V) ∈ S α} := fun {α β} hαβ =>
    let hiso := induceInduceIso G (hmono hαβ)
    ⟨forbSingle_of_emb (hmem α) hiso.toEmbedding, hmem β,
      by rw [numElems_congr_right G hiso, hnum α, hnum β]⟩
  have hcont : ∀ α : V, Order.IsSuccLimit α → S α = ⋃ β < α, S β := by
    intro α hlim; ext x; simp only [Set.mem_iUnion, Set.mem_Iio, S]
    refine ⟨fun hx => ?_, fun ⟨_, hβα, hx⟩ => lt_of_lt_of_le hx (max_le_max_left α₀ hβα.le)⟩
    by_cases hle : α ≤ α₀
    · rw [max_eq_left hle] at hx; rcases hlim.nonempty_Iio with ⟨β, hβα⟩
      exact ⟨β, hβα, lt_of_lt_of_le hx (le_max_left α₀ β)⟩
    · rw [max_eq_right (lt_of_not_ge hle).le] at hx
      rcases hlim.lt_iff_nonempty_Ioo.1 hx with ⟨β, hxβ, hβα⟩
      exact ⟨β, hβα, lt_of_lt_of_le hxβ (le_max_right α₀ β)⟩
  let C := mkSubsetChain (eqNumElemsClass G) G S hmono hmem hstrong hcont
  have hunion : (⋃ α : V, S α) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_Iio, Set.mem_univ, iff_true, S]
    rcases exists_gt_of_aleph0_le (le_trans hinf (Order.le_succ lam)) x with ⟨α, hxα⟩
    exact ⟨α, lt_of_lt_of_le hxα (le_max_right α₀ α)⟩
  exact (hTV C).1.false
    ((mkSubsetChainIso (eqNumElemsClass G) G S hmono hmem hstrong hcont).symm.toEmbedding.comp
      ⟨⟨fun x => ⟨x, by rw [hunion]; trivial⟩, fun _ _ h => congrArg Subtype.val h⟩, Iff.rfl⟩)

/-! ## Example 4.8 (`main.tex:487–491`) -/

/-- Example 4.8 (`main.tex:487–491`): `(Forb(K̄_{lam⁺}), ⪯_κ)` forbidding addition of an element
of the edgeless graph `K̄_{lam⁺}` over `κ` elements of `M`. -/
def edgelessNoAddClass (lam κ : Cardinal.{u}) : GraphClass.{u} :=
  forbStrongClass (fun _ : PUnit.{u + 1} => ⟨(Order.succ lam).ord.ToType, ⊥⟩) (fun _ => κ)

/-- Example 4.8 (sharp form, `main.tex:487–491`): when `ℵ₀ ≤ κ < lam⁺`,
`(Forb(K̄_{lam⁺}), ⪯_κ)` fails smoothness. -/
theorem not_smoothness_edgelessNoAddClass_of_lt {lam κ : Cardinal.{u}}
    (hinf : ℵ₀ ≤ κ) (hlt : κ < Order.succ lam) : ¬ Smoothness (edgelessNoAddClass lam κ) :=
  not_smoothness_forbStrongClass (fun _ => hinf) (fun _ => by simpa [Cardinal.mk_toType] using hlt)

/-- Example 4.8 (boundary disproof at `κ = lam⁺`): when `κ = lam⁺`, no induced subgraph of size
`lam⁺` of `K̄_{lam⁺}` embeds in any `M ∈ Forb(K̄_{lam⁺})`, so smoothness holds. -/
theorem smoothness_edgelessNoAddClass_eq {lam : Cardinal.{u}} :
    Smoothness (edgelessNoAddClass lam (Order.succ lam)) := by
  rw [smoothness_iff]; intro ι _ _ _ C W N g hcompat hN _
  have hNS := forb_of_emb hN (induceEmb N (Set.range (chainUnionLift C g hcompat)))
  refine ⟨hNS, hN, fun i A hAcard h _ => ?_⟩
  rcases (Cardinal.le_def _ _).1
    (by simpa [Cardinal.mk_toType] using hAcard : #((Order.succ lam).ord.ToType) ≤ #A) with ⟨e⟩
  exact (hNS i).false (h.comp ⟨e, by intro _ _; rfl⟩)

/-! ## Example 4.9 (`main.tex:495–511`) -/

/-- The class `(Forb(G), ⪯_n)` forbidding addition of an element of `G` over `n` elements of `M`. -/
def ForbFinNoAddClass (G : GraphModel.{u}) (n : ℕ) : GraphClass.{u} :=
  forbStrongClass (fun _ : PUnit.{u + 1} => G) (fun _ => (n : Cardinal.{u}))

/-- Example 4.9 (`main.tex:495–511`): `(Forb(K̄_{lam⁺}), ⪯_n)` for finite `n`. -/
def edgelessFinNoAddClass (lam : Cardinal.{u}) (n : ℕ) : GraphClass.{u} :=
  ForbFinNoAddClass ⟨(Order.succ lam).ord.ToType, ⊥⟩ n

private lemma forbStrong_of_no_cross {V₀ W : Type u} {G : SimpleGraph V₀} {M : SimpleGraph W}
    {S : Set W} {n : ℕ} (hn : 1 ≤ n)
    (hM : Forb (fun _ : PUnit.{u + 1} => (⟨V₀, G⟩ : GraphModel.{u})) M)
    (hcross : ∀ (a b : V₀) (u w : W), a ≠ b → u ∈ S → w ∉ S → ¬ (M.Adj u w ↔ G.Adj a b)) :
    ForbStrong (fun _ : PUnit.{u + 1} => (⟨V₀, G⟩ : GraphModel.{u}))
      (fun _ => (n : Cardinal.{u})) M S := by
  refine ⟨forb_of_emb hM (induceEmb M S), hM, ?_⟩
  rintro _ A hAcard h ⟨A', hA, h', hext, a', hout⟩
  have hpos : (0 : Cardinal.{u}) < n := by exact_mod_cast (by omega : 0 < n)
  rcases Set.nonempty_coe_sort.1 (Cardinal.mk_ne_zero_iff.1
    (ne_of_gt (lt_of_lt_of_le hpos hAcard))) with ⟨a₀, ha₀⟩
  have hne : a₀ ≠ a'.1 := fun heq => by
    have hsub : (⟨a₀, hA.1 ha₀⟩ : A') = a' := Subtype.ext heq
    rw [← hsub, hext ⟨a₀, ha₀⟩] at hout; exact hout (h ⟨a₀, ha₀⟩).2
  have hiff : M.Adj (h ⟨a₀, ha₀⟩).1 (h' a') ↔ G.Adj a₀ a'.1 :=
    hext ⟨a₀, ha₀⟩ ▸ h'.map_rel_iff
  exact hcross a₀ a'.1 (h ⟨a₀, ha₀⟩).1 (h' a') hne (h ⟨a₀, ha₀⟩).2 hout hiff

private lemma hasJEP_forbFinNoAdd_bot {V₀ : Type u} {n : ℕ} (hn : 1 ≤ n) :
    HasJEP (ForbFinNoAddClass ⟨V₀, ⊥⟩ n) := by
  rw [hasJEP_iff]; intro V₁ V₂ M₁ M₂ hM₁ hM₂
  have hjoin : Forb (fun _ : PUnit.{u + 1} => (⟨V₀, ⊥⟩ : GraphModel.{u})) (graphJoin M₁ M₂) :=
    fun _ => ⟨fun e => by
      by_cases hne : Nonempty V₀
      · obtain ⟨v₀⟩ := hne
        cases hv₀ : e v₀ with
        | inl _ =>
          refine (hM₁ .unit).false (factorEmbOfRange e (graphJoinInl M₁ M₂) fun v => ?_)
          cases hv : e v with
          | inl u => exact ⟨u, (graphJoinInl_apply M₁ M₂ u).symm⟩
          | inr _ => exact False.elim (e.map_rel_iff.1 (hv₀.symm ▸ hv.symm ▸ graphJoin_adj_inl_inr))
        | inr _ =>
          refine (hM₂ .unit).false (factorEmbOfRange e (graphJoinInr M₁ M₂) fun v => ?_)
          cases hv : e v with
          | inl _ => exact False.elim (e.map_rel_iff.1 (hv₀.symm ▸ hv.symm ▸ graphJoin_adj_inr_inl))
          | inr w => exact ⟨w, (graphJoinInr_apply M₁ M₂ w).symm⟩
      · let _ : IsEmpty V₀ := not_nonempty_iff.1 hne
        exact (hM₁ .unit).false ⟨⟨IsEmpty.elim ‹_›, fun v => IsEmpty.elim ‹_› v⟩,
          fun {v} => IsEmpty.elim ‹_› v⟩⟩
  refine ⟨V₁ ⊕ V₂, graphJoin M₁ M₂,
    ⟨⟨graphJoinInl M₁ M₂, hM₁, hjoin, forbStrong_of_no_cross hn hjoin fun _ _ _ w _ hu hw hiff => by
      rcases hu with ⟨_, rfl⟩; rw [graphJoinInl_apply] at hiff
      cases w with
      | inl u => exact hw ⟨u, graphJoinInl_apply M₁ M₂ u⟩
      | inr _ => exact hiff.1 graphJoin_adj_inl_inr⟩⟩,
    ⟨⟨graphJoinInr M₁ M₂, hM₂, hjoin, forbStrong_of_no_cross hn hjoin fun _ _ _ w _ hu hw hiff => by
      rcases hu with ⟨_, rfl⟩; rw [graphJoinInr_apply] at hiff
      cases w with
      | inl _ => exact hiff.1 graphJoin_adj_inr_inl
      | inr u => exact hw ⟨u, graphJoinInr_apply M₁ M₂ u⟩⟩⟩⟩

private lemma hasJEP_forbFinNoAdd_top {V₀ : Type u} {n : ℕ} (hn : 1 ≤ n) :
    HasJEP (ForbFinNoAddClass ⟨V₀, ⊤⟩ n) := by
  rw [hasJEP_iff]; intro V₁ V₂ M₁ M₂ hM₁ hM₂
  have hsum : Forb (fun _ : PUnit.{u + 1} => (⟨V₀, ⊤⟩ : GraphModel.{u})) (M₁ ⊕g M₂) :=
    fun _ => ⟨fun e => by
      by_cases hne : Nonempty V₀
      · obtain ⟨v₀⟩ := hne
        cases hv₀ : e v₀ with
        | inl u₀ =>
          refine (hM₁ .unit).false (factorEmbOfRange e (sumInlEmb M₁ M₂) fun v => ?_)
          by_cases hvv : v = v₀
          · exact ⟨u₀, hvv ▸ hv₀⟩
          · have hadj := e.map_rel_iff.2 (Ne.symm hvv)
            cases hv : e v with
            | inl u => exact ⟨u, rfl⟩ | inr _ => rw [hv₀, hv] at hadj; simp at hadj
        | inr w₀ =>
          refine (hM₂ .unit).false (factorEmbOfRange e (sumInrEmb M₁ M₂) fun v => ?_)
          by_cases hvv : v = v₀
          · exact ⟨w₀, hvv ▸ hv₀⟩
          · have hadj := e.map_rel_iff.2 (Ne.symm hvv)
            cases hv : e v with
            | inl _ => rw [hv₀, hv] at hadj; simp at hadj | inr w => exact ⟨w, rfl⟩
      · let _ : IsEmpty V₀ := not_nonempty_iff.1 hne
        exact (hM₁ .unit).false ⟨⟨IsEmpty.elim ‹_›, fun v => IsEmpty.elim ‹_› v⟩,
          fun {v} => IsEmpty.elim ‹_› v⟩⟩
  refine ⟨V₁ ⊕ V₂, M₁ ⊕g M₂,
    ⟨⟨sumInlEmb M₁ M₂, hM₁, hsum, forbStrong_of_no_cross hn hsum fun _ _ _ w hne hu hw hiff => by
      rcases hu with ⟨_, rfl⟩; cases w with
      | inl u'' => exact hw ⟨u'', rfl⟩ | inr _ => exact absurd (hiff.2 hne) (by simp [sumInlEmb])⟩⟩,
    ⟨⟨sumInrEmb M₁ M₂, hM₂, hsum, forbStrong_of_no_cross hn hsum fun _ _ _ w hne hu hw hiff => by
      rcases hu with ⟨_, rfl⟩; cases w with
      | inl _ => exact absurd (hiff.2 hne) (by simp [sumInrEmb]) | inr u'' => exact hw ⟨u'', rfl⟩⟩⟩⟩

/-- Example 4.9 (first part, `main.tex:495–498`): `(Forb(K̄_{lam⁺}), ⪯_n)` satisfies JEP for all
`1 ≤ n` (via the graph join `M₁ ∨g M₂`). -/
theorem hasJEP_edgelessFinNoAdd {lam : Cardinal.{u}} {n : ℕ} (hn : 1 ≤ n) :
    HasJEP (edgelessFinNoAddClass lam n) := hasJEP_forbFinNoAdd_bot hn

private lemma nat_lt_ord {κ : Cardinal.{u}} (hinf : ℵ₀ ≤ κ) (k : ℕ) : (k : Ordinal.{u}) < κ.ord :=
  (Ordinal.natCast_lt_omega0 k).trans_le
    (by simpa [Cardinal.ord_aleph0] using Cardinal.ord_le_ord.2 hinf)

private lemma card_lt_nat_toOrd {κ : Cardinal.{u}} (hinf : ℵ₀ ≤ κ) (n : ℕ) :
    #{x : κ.ord.ToType | x.toOrd.1 < (n : Ordinal.{u})} = (n : Cardinal.{u}) := by
  let e : ULift.{u} (Fin n) ≃ {x : κ.ord.ToType | x.toOrd.1 < (n : Ordinal.{u})} :=
    Equiv.ofBijective
      (fun k => ⟨Ordinal.ToType.mk ⟨(k.down.1 : Ordinal.{u}), nat_lt_ord hinf k.down.1⟩, by
        change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk _)).1 < (n : Ordinal.{u})
        simp only [OrderIso.symm_apply_apply]; exact_mod_cast k.down.2⟩)
      ⟨fun _ _ hab => ULift.ext (Fin.ext (Nat.cast_injective
          (congrArg Subtype.val (Ordinal.ToType.mk.injective (congrArg Subtype.val hab))))),
       fun ⟨x, hx⟩ => by
        have hx' : x.toOrd.1 < (n : Ordinal.{u}) := hx
        rcases Ordinal.lt_omega0.1 (hx'.trans (Ordinal.natCast_lt_omega0 n)) with ⟨k, hk⟩
        have hkn : k < n := by rw [hk] at hx'; exact_mod_cast hx'
        exact ⟨⟨⟨k, hkn⟩⟩, Subtype.ext (Ordinal.ToType.mk.symm.injective
          (Subtype.ext (by simpa [Ordinal.ToType.toOrd] using hk.symm)))⟩⟩
  rw [← Cardinal.mk_congr e]; simp

/-- Example 4.9 (second part, `main.tex:499–511`): for infinite `lam` and `1 ≤ n`,
`(Forb(K̄_{lam⁺}), ⪯_n)` has no Löwenheim–Skolem–Tarski number. -/
theorem not_hasLST_edgelessFinNoAdd {lam : Cardinal.{u}} (hinf : ℵ₀ ≤ lam) {n : ℕ} (hn : 1 ≤ n) :
    ¬ HasLST (edgelessFinNoAddClass lam n) := by
  classical
  intro hLST; rw [hasLST_iff] at hLST; rcases hLST with ⟨θ, hθ⟩; rw [isLSTBound_iff] at hθ
  let μ : Cardinal.{u} := Order.succ (max ℵ₀ (θ + (n : Cardinal.{u})))
  have hμ_inf : ℵ₀ ≤ μ := le_trans (le_max_left _ _) (Order.le_succ _)
  have hμ_gt : θ + (n : Cardinal.{u}) < μ := lt_of_le_of_lt (le_max_right _ _) (Order.lt_succ _)
  have hsucc_inf : ℵ₀ ≤ Order.succ lam := le_trans hinf (Order.le_succ lam)
  let V : Type u := μ.ord.ToType
  let N : SimpleGraph V :=
    { Adj := fun x y =>
        (n : Ordinal.{u}) ≤ x.toOrd.1 ∧ (n : Ordinal.{u}) ≤ y.toOrd.1 ∧
          (x.toOrd.1 + (n : Ordinal.{u}) ≤ y.toOrd.1 ∨ y.toOrd.1 + (n : Ordinal.{u}) ≤ x.toOrd.1)
      symm := ⟨fun _ _ ⟨h1, h2, h3⟩ => ⟨h2, h1, h3.symm⟩⟩
      loopless := ⟨fun x ⟨_, _, h⟩ => by
        have h1 : (1 : Ordinal.{u}) ≤ (n : Ordinal.{u}) := by exact_mod_cast hn
        have hlt : x.toOrd.1 < x.toOrd.1 + (n : Ordinal.{u}) :=
          lt_of_lt_of_le ((Order.succ_eq_add_one x.toOrd.1) ▸ Order.lt_succ x.toOrd.1)
            (add_le_add_right h1 x.toOrd.1)
        rcases h with h | h <;> exact not_lt_of_ge h hlt⟩ }
  have hN_forb : Forb (fun _ : PUnit.{u + 1} =>
      (⟨(Order.succ lam).ord.ToType, ⊥⟩ : GraphModel.{u})) N := fun _ => ⟨fun e => by
    let f : Fin (2 * n + 1) ↪ V :=
      ⟨fun k => e (Ordinal.ToType.mk ⟨(k.1 : Ordinal.{u}), nat_lt_ord hsucc_inf k.1⟩),
        fun _ _ hab => Fin.ext (Nat.cast_injective
          (congrArg Subtype.val (Ordinal.ToType.mk.injective (e.injective hab))))⟩
    let s : Finset V := Finset.univ.image f
    let t : Finset V := s.filter (fun x => (n : Ordinal.{u}) ≤ x.toOrd.1)
    let small : Finset V := s.filter (fun x => ¬ (n : Ordinal.{u}) ≤ x.toOrd.1)
    have hsmall_le : small.card ≤ n := by
      have hsub : small ⊆ Finset.univ.image
          (fun k : Fin n => Ordinal.ToType.mk ⟨(k.1 : Ordinal.{u}), nat_lt_ord hμ_inf k.1⟩) := by
        intro x hx
        have hlt : x.toOrd.1 < (n : Ordinal.{u}) := lt_of_not_ge (Finset.mem_filter.1 hx).2
        rcases Ordinal.lt_omega0.1 (hlt.trans (Ordinal.natCast_lt_omega0 n)) with ⟨k, hk⟩
        have hkn : k < n := by rw [hk] at hlt; exact_mod_cast hlt
        refine Finset.mem_image.2 ⟨⟨k, hkn⟩, Finset.mem_univ _, Ordinal.ToType.mk.symm.injective
          (Subtype.ext (by simpa [Ordinal.ToType.toOrd] using hk.symm))⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    have ht_card : n + 1 ≤ t.card := by
      have hs : s.card = 2 * n + 1 := by
        rw [Finset.card_image_of_injective _ f.injective, Finset.card_fin]
      have hpart := Finset.card_filter_add_card_filter_not (s := s)
        (fun x => (n : Ordinal.{u}) ≤ x.toOrd.1)
      change t.card + small.card = s.card at hpart; omega
    let l : List V := t.sort (· ≤ ·)
    have hl_len : n + 1 ≤ l.length := by simpa [l] using ht_card
    have hpw : List.Pairwise (· ≤ ·) l := Finset.pairwise_sort t (· ≤ ·)
    have hnd : l.Nodup := Finset.sort_nodup t (· ≤ ·)
    have hstep : ∀ k : ℕ, (hk : k < l.length) →
        (l[0]'(by omega)).toOrd.1 + (k : Ordinal.{u}) ≤ (l[k]'hk).toOrd.1 := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hlt_o : (l[k]'(by omega)).toOrd.1 < (l[k + 1]'hk).toOrd.1 :=
          (Ordinal.ToType.mk.symm.lt_iff_lt).2 (lt_of_le_of_ne
            ((List.pairwise_iff_getElem.1 hpw) k (k + 1) (by omega) hk (Nat.lt_succ_self k))
            (fun heq => Nat.ne_of_lt (Nat.lt_succ_self k) ((List.Nodup.getElem_inj_iff hnd).1 heq)))
        calc (l[0]'(by omega)).toOrd.1 + ((k + 1 : ℕ) : Ordinal.{u})
            = ((l[0]'(by omega)).toOrd.1 + (k : Ordinal.{u})) + 1 := by
                rw [Nat.cast_succ, add_assoc]
          _ ≤ (l[k]'(by omega)).toOrd.1 + 1 := by
              simpa using (Ordinal.add_le_add_iff_right 1).2 (ih (by omega))
          _ = Order.succ (l[k]'(by omega)).toOrd.1 := (Order.succ_eq_add_one _).symm
          _ ≤ (l[k + 1]'hk).toOrd.1 := Order.succ_le_of_lt hlt_o
    have h0_mem : l[0]'(by omega) ∈ t := (Finset.mem_sort (· ≤ ·)).1 (List.getElem_mem _)
    have hn_mem : l[n]'(by omega) ∈ t := (Finset.mem_sort (· ≤ ·)).1 (List.getElem_mem _)
    have hadj : N.Adj (l[0]'(by omega)) (l[n]'(by omega)) :=
      ⟨(Finset.mem_filter.1 h0_mem).2, (Finset.mem_filter.1 hn_mem).2, Or.inl (hstep n (by omega))⟩
    rcases Finset.mem_image.1 (Finset.mem_filter.1 h0_mem).1 with ⟨_, _, hk₀⟩
    rcases Finset.mem_image.1 (Finset.mem_filter.1 hn_mem).1 with ⟨_, _, hkₙ⟩
    rw [← hk₀, ← hkₙ] at hadj; exact False.elim (e.map_rel_iff.1 hadj)⟩
  let A : Set V := {x : V | x.toOrd.1 < (n : Ordinal.{u})}
  rcases hθ N hN_forb A with ⟨S, hAS, hSstrong, hScard⟩
  have hSuniv : S = Set.univ := by
    ext x; simp only [Set.mem_univ, iff_true]; by_contra hxS
    let B : Set (Order.succ lam).ord.ToType := {z | z.toOrd.1 < (n : Ordinal.{u})}
    let z_n : (Order.succ lam).ord.ToType :=
      Ordinal.ToType.mk ⟨(n : Ordinal.{u}), nat_lt_ord hsucc_inf n⟩
    have hz_n_notB : z_n ∉ B := by
      change ¬ (Ordinal.ToType.mk.symm z_n).1 < (n : Ordinal.{u}); simp [z_n]
    have hA_no_adj : ∀ a ∈ A, ∀ y : V, ¬ N.Adj a y := fun _ ha _ hadj => not_lt_of_ge hadj.1 ha
    let mapB : ∀ z : (Order.succ lam).ord.ToType, z ∈ B → V := fun z hz =>
      Ordinal.ToType.mk ⟨z.toOrd.1, lt_trans (show z.toOrd.1 < (n : Ordinal.{u}) from hz)
        (nat_lt_ord hμ_inf n)⟩
    have hmapB_mem : ∀ z (hz : z ∈ B), mapB z hz ∈ A := fun z hz => by
      change (Ordinal.ToType.mk.symm (mapB z hz)).1 < (n : Ordinal.{u})
      simpa [mapB] using (show z.toOrd.1 < (n : Ordinal.{u}) from hz)
    have hmapB_inj : ∀ {z₁ z₂} (h₁ : z₁ ∈ B) (h₂ : z₂ ∈ B), mapB z₁ h₁ = mapB z₂ h₂ → z₁ = z₂ :=
      fun _ _ hab => by
        dsimp only [mapB] at hab
        have h' := congrArg Subtype.val (Ordinal.ToType.mk.injective hab)
        exact Ordinal.ToType.mk.symm.injective (Subtype.ext h')
    let h_emb : ((⊥ : SimpleGraph _).induce B) ↪g N.induce S :=
      ⟨⟨fun z => ⟨mapB z.1 z.2, hAS (hmapB_mem z.1 z.2)⟩,
        fun a b hab => Subtype.ext (hmapB_inj a.2 b.2 (congrArg Subtype.val hab))⟩,
        fun {a _} => ⟨fun hadj => hA_no_adj _ (hmapB_mem a.1 a.2) _ hadj, False.elim⟩⟩
    let h'_emb : ((⊥ : SimpleGraph _).induce (insert z_n B)) ↪g N :=
      { toFun := fun z => if hz : z.1 ∈ B then mapB z.1 hz else x
        inj' := fun a b hab => by
          dsimp only at hab; split_ifs at hab with ha hb hb
          · exact Subtype.ext (hmapB_inj ha hb hab)
          · exact False.elim (hxS (hab ▸ hAS (hmapB_mem a.1 ha)))
          · exact False.elim (hxS (hab.symm ▸ hAS (hmapB_mem b.1 hb)))
          · exact Subtype.ext ((a.2.resolve_right ha).trans (b.2.resolve_right hb).symm)
        map_rel_iff' := fun {a b} => by
          change N.Adj (if hz : a.1 ∈ B then mapB a.1 hz else x)
            (if hz : b.1 ∈ B then mapB b.1 hz else x) ↔ False
          split_ifs with ha hb hb
          · exact ⟨hA_no_adj _ (hmapB_mem a.1 ha) _, False.elim⟩
          · exact ⟨hA_no_adj _ (hmapB_mem a.1 ha) _, False.elim⟩
          · exact ⟨fun h => hA_no_adj _ (hmapB_mem b.1 hb) _ h.symm, False.elim⟩
          · exact ⟨N.loopless.irrefl x, False.elim⟩ }
    refine hSstrong.2.2 .unit B (card_lt_nat_toOrd hsucc_inf n).symm.le h_emb
      ⟨insert z_n B, Set.ssubset_insert hz_n_notB, h'_emb, fun a => by
        change (if hz : a.1 ∈ B then mapB a.1 hz else x) = mapB a.1 a.2; simp [a.2],
      ⟨z_n, Set.mem_insert z_n B⟩, by
        change (if hz : z_n ∈ B then mapB z_n hz else x) ∉ S; simp [hz_n_notB, hxS]⟩
  rw [hSuniv, Cardinal.mk_univ, show #V = μ by simp [V, Cardinal.mk_toType],
    card_lt_nat_toOrd hμ_inf n] at hScard; exact not_le_of_gt hμ_gt hScard

/-! ## Example 4.10 (`main.tex:515–527`) -/

/-- Literal "at most `n`" extension condition of Example 4.10 (`main.tex:515–522`). -/
def HasAtMostNExtensionProp (G : GraphModel.{u}) (n : ℕ) : Prop :=
  ∀ (V₁ V₂ : Set G.V), 1 ≤ #V₁ → #V₁ ≤ (n : Cardinal.{u}) →
    1 ≤ #V₂ → #V₂ ≤ (n : Cardinal.{u}) →
    ∃ G₃ : SimpleGraph (V₁ ⊕ V₂),
      (∀ a b : V₁, G₃.Adj (.inl a) (.inl b) ↔ G.graph.Adj a.1 b.1) ∧
      (∀ a b : V₂, G₃.Adj (.inr a) (.inr b) ↔ G.graph.Adj a.1 b.1) ∧
      (∀ v : V₁, IsEmpty (G₃.induce (insert (.inl v) (Set.range Sum.inr)) ↪g G.graph)) ∧
      (∀ v : V₂, IsEmpty (G₃.induce (insert (.inr v) (Set.range Sum.inl)) ↪g G.graph))

/-- Under the literal "at most `n`" condition of Example 4.10 (`1 ≤ n`), `G` must be complete or
edgeless. -/
theorem complete_or_edgeless_of_atMostNExtensionProp {G : GraphModel.{u}} {n : ℕ} (hn : 1 ≤ n)
    (h : HasAtMostNExtensionProp G n) : G.graph = ⊤ ∨ G.graph = ⊥ := by
  by_contra hne; push Not at hne
  have hex_nonedge : ∃ u v : G.V, u ≠ v ∧ ¬ G.graph.Adj u v := by
    by_contra hall; push Not at hall; apply hne.1; ext x y; exact ⟨fun hxy => hxy.ne, hall x y⟩
  have hex_edge : ∃ u v : G.V, G.graph.Adj u v := by
    by_contra hall; push Not at hall; apply hne.2; ext x y; exact ⟨hall x y, False.elim⟩
  rcases hex_nonedge with ⟨w₁, w₂, hwne, hwnadj⟩; rcases hex_edge with ⟨u₁, u₂, huadj⟩
  have h1 : (1 : Cardinal.{u}) ≤ (n : Cardinal.{u}) := by exact_mod_cast hn
  rcases h {u₁} {u₁} (by simp) (by simpa using h1) (by simp) (by simpa using h1) with
    ⟨G₃, _, _, hno₁, _⟩
  let a : ({u₁} : Set G.V) := ⟨u₁, rfl⟩
  have mk2 : ∀ {p q : G.V}, p ≠ q → (G.graph.Adj p q ↔ G₃.Adj (.inl a) (.inr a)) → False := by
    intro p q hpq hiff
    refine (hno₁ a).false
      { toFun := fun z => match z.1 with | .inl _ => p | .inr _ => q
        inj' := fun ⟨x, _⟩ ⟨y, _⟩ hxy => by
          rcases x with x | x <;> rcases y with y | y
          · exact Subtype.ext (congrArg Sum.inl (Subtype.ext (x.2.trans y.2.symm)))
          · exact absurd hxy hpq
          · exact absurd hxy.symm hpq
          · exact Subtype.ext (congrArg Sum.inr (Subtype.ext (x.2.trans y.2.symm)))
        map_rel_iff' := fun {x y} => by
          rcases x with ⟨x | x, _⟩ <;> rcases y with ⟨y | y, _⟩
          · have : x = y := Subtype.ext (x.2.trans y.2.symm); subst this; simp
          · have hx : x = a := Subtype.ext x.2; have hy : y = a := Subtype.ext y.2
            subst hx; subst hy; exact hiff
          · have hx : x = a := Subtype.ext x.2; have hy : y = a := Subtype.ext y.2
            subst hx; subst hy; exact ⟨fun h => (hiff.1 h.symm).symm, fun h => (hiff.2 h.symm).symm⟩
          · have : x = y := Subtype.ext (x.2.trans y.2.symm); subst this; simp }
  by_cases hadj3 : G₃.Adj (.inl a) (.inr a)
  · exact mk2 huadj.ne (by simp [huadj, hadj3])
  · exact mk2 hwne (by simp [hwnadj, hadj3])

/-- Example 4.10 (literal at-most-`n` form, `main.tex:515–525`): under `HasAtMostNExtensionProp`
for `1 ≤ n`, `(Forb(G), ⪯_n)` satisfies JEP (via disjoint union if `G = ⊤`, join if `G = ⊥`). -/
theorem hasJEP_of_atMostNExtensionProp {G : GraphModel.{u}} {n : ℕ} (hn : 1 ≤ n)
    (h : HasAtMostNExtensionProp G n) : HasJEP (ForbFinNoAddClass G n) := by
  rcases G with ⟨V₀, Gr⟩
  rcases complete_or_edgeless_of_atMostNExtensionProp hn h with htop | hbot
  · change Gr = ⊤ at htop; subst htop; exact hasJEP_forbFinNoAdd_top hn
  · change Gr = ⊥ at hbot; subst hbot; exact hasJEP_forbFinNoAdd_bot hn

/-- Exact-size `n` variant of Example 4.10's extension condition (`|V₁| = |V₂| = n`). -/
def HasExactNExtensionProp (G : GraphModel.{u}) (n : ℕ) : Prop :=
  ∀ (V₁ V₂ : Set G.V), #V₁ = (n : Cardinal.{u}) → #V₂ = (n : Cardinal.{u}) →
    ∃ G₃ : SimpleGraph (V₁ ⊕ V₂),
      (∀ a b : V₁, G₃.Adj (.inl a) (.inl b) ↔ G.graph.Adj a.1 b.1) ∧
      (∀ a b : V₂, G₃.Adj (.inr a) (.inr b) ↔ G.graph.Adj a.1 b.1) ∧
      (∀ v : V₁, IsEmpty (G₃.induce (insert (.inl v) (Set.range Sum.inr)) ↪g G.graph)) ∧
      (∀ v : V₂, IsEmpty (G₃.induce (insert (.inr v) (Set.range Sum.inl)) ↪g G.graph))

/-- Example 4.10 (exact-`n` counterexample): for infinite `lam`, `G = K_{lam⁺} ⊔ K_{lam⁺}` has
size `lam⁺` and satisfies `HasExactNExtensionProp G 2`, yet `(Forb(G), ⪯_2)` fails JEP. -/
theorem exists_exactNExtensionProp_not_hasJEP {lam : Cardinal.{u}} (hinf : ℵ₀ ≤ lam) :
    ∃ G : GraphModel.{u}, #G.V = Order.succ lam ∧ HasExactNExtensionProp G 2 ∧
      ¬ HasJEP (ForbFinNoAddClass G 2) := by
  classical
  let T : Type u := (Order.succ lam).ord.ToType; let V : Type u := T ⊕ T
  let G : SimpleGraph V := (⊤ : SimpleGraph T) ⊕g (⊤ : SimpleGraph T)
  have hsucc_inf : ℵ₀ ≤ Order.succ lam := le_trans hinf (Order.le_succ lam)
  have hmk_V : #V = Order.succ lam := by
    rw [Cardinal.mk_sum, show #T = Order.succ lam by simp [T, Cardinal.mk_toType], Cardinal.lift_id]
    exact Cardinal.add_eq_self hsucc_inf
  have hnoP3 : ∀ a b c : V, G.Adj a b → G.Adj b c → a ≠ c → G.Adj a c := fun a b c hab hbc hac => by
    cases a <;> cases b <;> cases c <;>
      simp only [G, SimpleGraph.sum_adj, SimpleGraph.top_adj] at hab hbc ⊢ <;>
      exact fun h => hac (by rw [h])
  have hnoI3 : ∀ a b c : V, a ≠ b → a ≠ c → b ≠ c → G.Adj a b ∨ G.Adj a c ∨ G.Adj b c := by
    intro a b c hab hac hbc
    cases a <;> cases b <;> cases c <;> simp [G] at hab hac hbc ⊢ <;> tauto
  have hG_exact : HasExactNExtensionProp ⟨V, G⟩ 2 := by
    intro V₁ V₂ hV₁ hV₂
    rcases Cardinal.eq.1 (by simpa using hV₁.symm : #(ULift.{u} (Fin 2)) = #V₁) with ⟨e₁⟩
    rcases Cardinal.eq.1 (by simpa using hV₂.symm : #(ULift.{u} (Fin 2)) = #V₂) with ⟨e₂⟩
    let a₀ := e₁ ⟨0⟩; let a₁ := e₁ ⟨1⟩; let b₀ := e₂ ⟨0⟩; let b₁ := e₂ ⟨1⟩
    have ha_ne : a₀ ≠ a₁ := fun h => absurd (e₁.injective h) (by decide)
    have hb_ne : b₀ ≠ b₁ := fun h => absurd (e₂.injective h) (by decide)
    have two_eq : ∀ {α : Type u} (e : ULift.{u} (Fin 2) ≃ α) (x : α), x = e ⟨0⟩ ∨ x = e ⟨1⟩ := by
      intro α e x; have hx := e.apply_symm_apply x; rcases hk : e.symm x with ⟨k⟩; rw [hk] at hx
      fin_cases k <;> first | exact Or.inl hx.symm | exact Or.inr hx.symm
    have ha_eq : ∀ x : V₁, x = a₀ ∨ x = a₁ := two_eq e₁
    have hb_eq : ∀ y : V₂, y = b₀ ∨ y = b₁ := two_eq e₂
    let cross : V₁ → V₂ → Prop := fun x y =>
      if G.Adj a₀.1 a₁.1 then
        if G.Adj b₀.1 b₁.1 then (x = a₀ ∧ y = b₀) ∨ (x = a₁ ∧ y = b₁) else x = a₀
      else if G.Adj b₀.1 b₁.1 then y = b₀ else False
    let G₃ : SimpleGraph (V₁ ⊕ V₂) :=
      { Adj := fun p q => match p, q with
          | .inl x, .inl y => G.Adj x.1 y.1 | .inr x, .inr y => G.Adj x.1 y.1
          | .inl x, .inr y => cross x y     | .inr y, .inl x => cross x y
        symm := ⟨fun p q h => by cases p <;> cases q <;> first | exact h.symm | exact h⟩
        loopless := ⟨fun p h => by cases p <;> exact G.loopless.irrefl _ h⟩ }
    have no3 : ∀ {S : Set (V₁ ⊕ V₂)} {p q r : V₁ ⊕ V₂},
        p ∈ S → q ∈ S → r ∈ S → p ≠ q → p ≠ r → q ≠ r →
        ((G₃.Adj p q ∧ G₃.Adj q r ∧ ¬ G₃.Adj p r) ∨
          (¬ G₃.Adj p q ∧ ¬ G₃.Adj p r ∧ ¬ G₃.Adj q r)) → IsEmpty (G₃.induce S ↪g G) := by
      intro S p q r hp hq hr hpq hpr hqr hpat; refine ⟨fun φ => ?_⟩
      have huv : φ ⟨p, hp⟩ ≠ φ ⟨q, hq⟩ := fun h => hpq (congrArg Subtype.val (φ.injective h))
      have huw : φ ⟨p, hp⟩ ≠ φ ⟨r, hr⟩ := fun h => hpr (congrArg Subtype.val (φ.injective h))
      have hvw : φ ⟨q, hq⟩ ≠ φ ⟨r, hr⟩ := fun h => hqr (congrArg Subtype.val (φ.injective h))
      rcases hpat with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · have h1' : G.Adj (φ ⟨p, hp⟩) (φ ⟨q, hq⟩) := φ.map_rel_iff.2 h1
        have h2' : G.Adj (φ ⟨q, hq⟩) (φ ⟨r, hr⟩) := φ.map_rel_iff.2 h2
        exact h3 (φ.map_rel_iff.1 (hnoP3 _ _ _ h1' h2' huw))
      · rcases hnoI3 _ _ _ huv huw hvw with h | h | h
        · exact h1 (φ.map_rel_iff.1 h)
        · exact h2 (φ.map_rel_iff.1 h)
        · exact h3 (φ.map_rel_iff.1 h)
    refine ⟨G₃, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun v => ?_, fun v => ?_⟩
    · let S : Set (V₁ ⊕ V₂) := insert (.inl v) (Set.range Sum.inr)
      have hm0 : .inr b₀ ∈ S := Set.mem_insert_of_mem _ ⟨b₀, rfl⟩
      have hm1 : .inr b₁ ∈ S := Set.mem_insert_of_mem _ ⟨b₁, rfl⟩
      have hmv : .inl v ∈ S := Set.mem_insert _ _
      by_cases hA : G.Adj a₀.1 a₁.1 <;> by_cases hB : G.Adj b₀.1 b₁.1
      · rcases ha_eq v with rfl | rfl
        · exact no3 hmv hm0 hm1 (by simp) (by simp) (by simp [hb_ne])
            (Or.inl ⟨by simp [G₃, cross, hA, hB], hB,
              by simp [G₃, cross, hA, hB, hb_ne.symm, ha_ne]⟩)
        · exact no3 hmv hm1 hm0 (by simp) (by simp) (by simp [hb_ne.symm])
            (Or.inl ⟨by simp [G₃, cross, hA, hB], hB.symm,
              by simp [G₃, cross, hA, hB, hb_ne, ha_ne.symm]⟩)
      · rcases ha_eq v with rfl | rfl
        · exact no3 hm0 hmv hm1 (by simp) (by simp [hb_ne]) (by simp)
            (Or.inl ⟨by simp [G₃, cross, hA, hB], by simp [G₃, cross, hA, hB], hB⟩)
        · exact no3 hmv hm0 hm1 (by simp) (by simp) (by simp [hb_ne])
            (Or.inr ⟨by simp [G₃, cross, hA, hB, ha_ne.symm],
              by simp [G₃, cross, hA, hB, ha_ne.symm], hB⟩)
      · exact no3 hmv hm0 hm1 (by simp) (by simp) (by simp [hb_ne])
          (Or.inl ⟨by simp [G₃, cross, hA, hB], hB, by simp [G₃, cross, hA, hB, hb_ne.symm]⟩)
      · exact no3 hmv hm0 hm1 (by simp) (by simp) (by simp [hb_ne])
          (Or.inr ⟨by simp [G₃, cross, hA, hB], by simp [G₃, cross, hA, hB], hB⟩)
    · let S : Set (V₁ ⊕ V₂) := insert (.inr v) (Set.range Sum.inl)
      have hm0 : .inl a₀ ∈ S := Set.mem_insert_of_mem _ ⟨a₀, rfl⟩
      have hm1 : .inl a₁ ∈ S := Set.mem_insert_of_mem _ ⟨a₁, rfl⟩
      have hmv : .inr v ∈ S := Set.mem_insert _ _
      by_cases hA : G.Adj a₀.1 a₁.1 <;> by_cases hB : G.Adj b₀.1 b₁.1
      · rcases hb_eq v with rfl | rfl
        · exact no3 hmv hm0 hm1 (by simp) (by simp) (by simp [ha_ne])
            (Or.inl ⟨by simp [G₃, cross, hA, hB], hA,
              by simp [G₃, cross, hA, hB, ha_ne.symm, hb_ne]⟩)
        · exact no3 hmv hm1 hm0 (by simp) (by simp) (by simp [ha_ne.symm])
            (Or.inl ⟨by simp [G₃, cross, hA, hB], hA.symm,
              by simp [G₃, cross, hA, hB, ha_ne, hb_ne.symm]⟩)
      · exact no3 hmv hm0 hm1 (by simp) (by simp) (by simp [ha_ne])
          (Or.inl ⟨by simp [G₃, cross, hA, hB], hA, by simp [G₃, cross, hA, hB, ha_ne.symm]⟩)
      · rcases hb_eq v with rfl | rfl
        · exact no3 hm0 hmv hm1 (by simp) (by simp [ha_ne]) (by simp)
            (Or.inl ⟨by simp [G₃, cross, hA, hB], by simp [G₃, cross, hA, hB], hA⟩)
        · exact no3 hmv hm0 hm1 (by simp) (by simp) (by simp [ha_ne])
            (Or.inr ⟨by simp [G₃, cross, hA, hB, hb_ne.symm],
              by simp [G₃, cross, hA, hB, hb_ne.symm], hA⟩)
      · exact no3 hmv hm0 hm1 (by simp) (by simp) (by simp [ha_ne])
          (Or.inr ⟨by simp [G₃, cross, hA, hB], by simp [G₃, cross, hA, hB], hA⟩)
  refine ⟨⟨V, G⟩, hmk_V, hG_exact, fun hJEP => ?_⟩; rw [hasJEP_iff] at hJEP
  have hfin_forb : ∀ k : ℕ, Forb (fun _ : PUnit.{u + 1} => (⟨V, G⟩ : GraphModel.{u}))
      (⊤ : SimpleGraph (ULift.{u} (Fin k))) := fun k => forb_of_card_lt fun _ => by
    change #(ULift.{u} (Fin k)) < #V; rw [hmk_V]
    exact (by simp : #(ULift.{u} (Fin k)) < ℵ₀).trans_le hsucc_inf
  rcases hJEP (hfin_forb 3) (hfin_forb 4) with ⟨V₃, M₃, ⟨f₁⟩, ⟨f₂⟩⟩
  have hex_x : ∃ x : V₃, x ∉ Set.range f₁.toEmbedding := by
    by_contra hall; push Not at hall
    have hle : (4 : Cardinal.{u}) ≤ 3 := by
      simpa using Cardinal.mk_le_of_injective
        (f := fun y : ULift.{u} (Fin 4) => (hall (f₂.toEmbedding y)).choose) fun a b hab =>
          f₂.toEmbedding.injective (by
            dsimp only at hab
            rw [← (hall (f₂.toEmbedding a)).choose_spec,
              ← (hall (f₂.toEmbedding b)).choose_spec, hab])
    have : (4 : ℕ) ≤ 3 := by exact_mod_cast hle
    omega
  rcases hex_x with ⟨x, hx⟩
  let mkT (k : ℕ) : T := Ordinal.ToType.mk ⟨(k : Ordinal.{u}), nat_lt_ord hsucc_inf k⟩
  have hmkT_inj : Function.Injective mkT := fun _ _ h =>
    Nat.cast_injective (congrArg Subtype.val (Ordinal.ToType.mk.injective h))
  let v0 : V := .inl (mkT 0); let v1 : V := .inl (mkT 1)
  have ht01 : mkT 0 ≠ mkT 1 := fun h => absurd (hmkT_inj h) (by decide)
  have ht02 : mkT 0 ≠ mkT 2 := fun h => absurd (hmkT_inj h) (by decide)
  have ht12 : mkT 1 ≠ mkT 2 := fun h => absurd (hmkT_inj h) (by decide)
  have hv01 : v0 ≠ v1 := fun h => ht01 (Sum.inl.inj h)
  have hcontra : ∀ (i j : Fin 3), i ≠ j →
      (M₃.Adj x (f₁.toEmbedding ⟨i⟩) ↔ M₃.Adj x (f₁.toEmbedding ⟨j⟩)) → False := by
    intro i j hij hsame; let u := f₁.toEmbedding ⟨i⟩; let v := f₁.toEmbedding ⟨j⟩
    have huv : u ≠ v := fun h => hij (congrArg ULift.down (f₁.toEmbedding.injective h))
    have hadj_uv : M₃.Adj u v := f₁.toEmbedding.map_rel_iff.2 (fun h => hij (congrArg ULift.down h))
    have hxu : x ≠ u := fun h => hx ⟨⟨i⟩, h.symm⟩; have hxv : x ≠ v := fun h => hx ⟨⟨j⟩, h.symm⟩
    let A : Set V := {v0, v1}
    have hAcard : (2 : Cardinal.{u}) ≤ #A := by
      rw [show A = insert v0 {v1} from rfl,
        Cardinal.mk_insert (show v0 ∉ ({v1} : Set V) from hv01), Cardinal.mk_singleton]
      exact_mod_cast (le_refl 2 : 2 ≤ 1 + 1)
    let h_emb : G.induce A ↪g M₃.induce (Set.range f₁.toEmbedding) :=
      { toFun := fun z => if z.1 = v0 then ⟨u, ⟨⟨i⟩, rfl⟩⟩ else ⟨v, ⟨⟨j⟩, rfl⟩⟩
        inj' := fun ⟨a, ha⟩ ⟨b, hb⟩ hab => by
          have hab' := congrArg Subtype.val hab
          dsimp only at hab'; simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
            simp [hv01.symm, huv, huv.symm] at hab' ⊢
        map_rel_iff' := fun {a b} => by
          rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
          simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
            simp [hv01.symm, v0, v1, G, ht01, ht01.symm, hadj_uv, hadj_uv.symm] }
    have step : ∀ (w : V), w ≠ v0 → w ≠ v1 →
        (M₃.Adj x u ↔ G.Adj w v0) → (M₃.Adj x v ↔ G.Adj w v1) → False := by
      intro w hw0 hw1 hwu hwv
      have hw : w ∉ A := fun h => h.elim hw0 hw1
      have hwu' : M₃.Adj u x ↔ G.Adj v0 w := by rw [M₃.adj_comm, G.adj_comm]; exact hwu
      have hwv' : M₃.Adj v x ↔ G.Adj v1 w := by rw [M₃.adj_comm, G.adj_comm]; exact hwv
      let h' : G.induce (insert w A) ↪g M₃ :=
        { toFun := fun z => if z.1 = v0 then u else if z.1 = v1 then v else x
          inj' := fun ⟨a, ha⟩ ⟨b, hb⟩ hab => by
            dsimp only at hab; simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
            rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
              simp [hw0, hw1, hv01.symm, hxu, hxu.symm, hxv, hxv.symm, huv, huv.symm] at hab ⊢
          map_rel_iff' := fun {a b} => by
            rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
            change M₃.Adj (if a = v0 then u else if a = v1 then v else x)
              (if b = v0 then u else if b = v1 then v else x) ↔ G.Adj a b
            simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
            rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
              simp [hw0, hw1, hv01.symm, hwu, hwu', hwv, hwv', v0, v1, G, ht01, ht01.symm,
                hadj_uv, hadj_uv.symm] }
      refine f₁.strong_range.2.2 .unit A hAcard h_emb
        ⟨insert w A, Set.ssubset_insert hw, h', fun ⟨a, ha⟩ => by
          change (if a = v0 then u else if a = v1 then v else x) =
            (if a = v0 then (⟨u, ⟨⟨i⟩, rfl⟩⟩ : Set.range f₁.toEmbedding)
              else ⟨v, ⟨⟨j⟩, rfl⟩⟩).1
          simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
          rcases ha with rfl | rfl <;> first | (simp; done) | simp [hv01.symm],
        ⟨w, Set.mem_insert w A⟩, by
          change (if w = v0 then u else if w = v1 then v else x) ∉ Set.range f₁.toEmbedding
          simp [hw0, hw1, hx]⟩
    by_cases hax : M₃.Adj x u
    · have haxv : M₃.Adj x v := hsame.1 hax
      exact step (.inl (mkT 2)) (fun h => ht02 (Sum.inl.inj h).symm)
        (fun h => ht12 (Sum.inl.inj h).symm)
        (by simp [v0, G, hax, ht02.symm]) (by simp [v1, G, haxv, ht12.symm])
    · have hnaxv : ¬ M₃.Adj x v := fun h => hax (hsame.2 h)
      exact step (.inr (mkT 0)) (by simp [v0]) (by simp [v1])
        (by simp [v0, G, hax]) (by simp [v1, G, hnaxv])
  by_cases h01 : M₃.Adj x (f₁.toEmbedding ⟨0⟩) ↔ M₃.Adj x (f₁.toEmbedding ⟨1⟩)
  · exact hcontra 0 1 (by decide) h01
  · by_cases h02 : M₃.Adj x (f₁.toEmbedding ⟨0⟩) ↔ M₃.Adj x (f₁.toEmbedding ⟨2⟩)
    · exact hcontra 0 2 (by decide) h02
    · exact hcontra 1 2 (by decide) (by tauto)

/-! ## Remark 4.11 (`main.tex:542–544`) -/

private lemma boundedFormula_realize_iso {V W α : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : ∀ {k : ℕ} (φ : Language.graph.BoundedFormula α k)
    (v : α → V) (xs : Fin k → V),
    @Language.BoundedFormula.Realize Language.graph W H.structure α k φ (e ∘ v) (e ∘ xs) ↔
      @Language.BoundedFormula.Realize Language.graph V G.structure α k φ v xs := by
  have hterm : ∀ {k : ℕ} (v : α → V) (xs : Fin k → V) (t : Language.graph.Term (α ⊕ Fin k)),
      @Language.Term.realize Language.graph W H.structure _ (Sum.elim (e ∘ v) (e ∘ xs)) t =
      e (@Language.Term.realize Language.graph V G.structure _ (Sum.elim v xs) t) := by
    intro _ _ _ t; cases t with | var u => cases u <;> rfl | func fn _ => exact Empty.elim fn
  intro k φ; induction φ with
  | falsum => intro _ _; exact Iff.rfl
  | equal t₁ t₂ =>
    intro v xs; change _ = _ ↔ _ = _; rw [hterm v xs t₁, hterm v xs t₂]; exact e.injective.eq_iff
  | rel R ts =>
    intro v xs; cases R with
    | adj =>
      change H.Adj _ _ ↔ G.Adj _ _; dsimp only
      rw [hterm v xs (ts 0), hterm v xs (ts 1)]; exact e.map_rel_iff
  | imp _ _ ih₁ ih₂ => intro v xs; exact imp_congr (ih₁ v xs) (ih₂ v xs)
  | all _ ih =>
    intro v xs; refine ⟨fun h a => ?_, fun h b => ?_⟩
    · have h' := h (e a)
      rw [show Fin.snoc (e ∘ xs) (e a) = e ∘ Fin.snoc xs a from
        funext fun i => Fin.lastCases (by simp) (by simp) i] at h'
      exact (ih v (Fin.snoc xs a)).1 h'
    · have h' := (ih v (Fin.snoc xs (e.symm b))).2 (h (e.symm b))
      rw [show e ∘ Fin.snoc xs (e.symm b) = Fin.snoc (e ∘ xs) b from
        funext fun i => Fin.lastCases (by simp) (by simp) i] at h'; exact h'

private lemma graphFOType_eq_of_iso {V α : Type*} {G : SimpleGraph V} {f : α → V} {x y : V}
    (e : G ≃g G) (hfix : ∀ a, e (f a) = f a) (hxy : e x = y) :
    graphFOType G f x = graphFOType G f y := by
  apply SetLike.ext; intro ψ; let φ := Language.Formula.equivSentence.symm ψ
  rw [(Language.Formula.equivSentence.apply_symm_apply ψ).symm,
    formula_mem_graphFOType_iff, formula_mem_graphFOType_iff]
  have h := boundedFormula_realize_iso e φ (Option.elim' x f) default
  rw [show e ∘ Option.elim' x f = Option.elim' y f from funext fun o => Option.casesOn o hxy hfix,
    show e ∘ (default : Fin 0 → V) = default from funext fun i => Fin.elim0 i] at h
  exact h.symm

/-- Remark 4.11 (disproof at `n = 0`): the infinite disjoint union of edges `⊔_ω K₂` is vertex-
transitive, so all vertices realize the same complete `L_{ω,ω}` 1-type over `∅`, yet it is
neither complete nor edgeless. -/
theorem exists_infinite_nontrivial_foType_const_zero :
    ∃ G : GraphModel.{u}, Infinite G.V ∧
      (∀ A : Set G.V, #A = 0 → ∀ x y : G.V, x ∉ A → y ∉ A →
        graphFOType G.graph ((↑) : A → G.V) x = graphFOType G.graph ((↑) : A → G.V) y) ∧
      G.graph ≠ ⊤ ∧ G.graph ≠ ⊥ := by
  let V : Type u := ULift.{u} (ℕ × Fin 2)
  let G : SimpleGraph V :=
    { Adj := fun x y => x.down.1 = y.down.1 ∧ x.down.2 ≠ y.down.2
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
      loopless := ⟨fun _ ⟨_, h2⟩ => h2 rfl⟩ }
  refine ⟨⟨V, G⟩, inferInstance, ?_, ?_, ?_⟩
  · intro A hA x y _ _; have hAempty : IsEmpty A := Cardinal.mk_eq_zero_iff.1 hA
    let σ₁ : Equiv.Perm ℕ := Equiv.swap x.down.1 y.down.1
    let σ₂ : Equiv.Perm (Fin 2) := if x.down.2 = y.down.2 then Equiv.refl _ else Equiv.swap 0 1
    let e : G ≃g G :=
      ⟨⟨fun z => ⟨(σ₁ z.down.1, σ₂ z.down.2)⟩, fun z => ⟨(σ₁.symm z.down.1, σ₂.symm z.down.2)⟩,
        fun ⟨⟨_, _⟩⟩ => by simp, fun ⟨⟨_, _⟩⟩ => by simp⟩,
        fun {_ _} => and_congr σ₁.injective.eq_iff σ₂.injective.ne_iff⟩
    refine graphFOType_eq_of_iso e (fun a => IsEmpty.elim hAempty a) (ULift.ext (Prod.ext
      (Equiv.swap_apply_left _ _) (by
        change σ₂ x.down.2 = y.down.2; dsimp only [σ₂]; split_ifs with h
        · exact h
        · rcases x with ⟨⟨_, ix⟩⟩; rcases y with ⟨⟨_, iy⟩⟩
          fin_cases ix <;> fin_cases iy <;> simp at h ⊢)))
  · intro htop; change G = ⊤ at htop
    have h : G.Adj ⟨(0, 0)⟩ ⟨(1, 0)⟩ :=
      htop ▸ (by decide : (⊤ : SimpleGraph V).Adj ⟨(0, 0)⟩ ⟨(1, 0)⟩)
    exact absurd h.1 (by decide)
  · intro hbot; change G = ⊥ at hbot
    exact (hbot ▸ (⟨rfl, by decide⟩ : G.Adj ⟨(0, 0)⟩ ⟨(0, 1)⟩) :
      (⊥ : SimpleGraph V).Adj ⟨(0, 0)⟩ ⟨(0, 1)⟩)

/-- Remark 4.11 (sharp quantifier-free version, `main.tex:542–544`): if `1 ≤ n`, `n + 2 ≤ #V`,
and over every `n`-element set `A` all `x, y ∉ A` share the same quantifier-free 1-type, then `G`
is complete or edgeless. -/
theorem complete_or_edgeless_of_qfType_const {V : Type u} (G : SimpleGraph V) {n : ℕ} (hn : 1 ≤ n)
    (hcard : ((n + 2 : ℕ) : Cardinal.{u}) ≤ #V)
    (hconst : ∀ A : Set V, #A = (n : Cardinal.{u}) → ∀ x y : V, x ∉ A → y ∉ A →
      graphQFType G ((↑) : A → V) x = graphQFType G ((↑) : A → V) y) :
    G = ⊤ ∨ G = ⊥ := by
  classical
  by_contra hne; push Not at hne
  have hex_nonedge : ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ ¬ G.Adj w₁ w₂ := by
    by_contra hall; push Not at hall; apply hne.1; ext x y; exact ⟨fun h => h.ne, hall x y⟩
  have hex_edge : ∃ u v : V, G.Adj u v := by
    by_contra hall; push Not at hall; apply hne.2; ext x y; exact ⟨hall x y, False.elim⟩
  rcases hex_nonedge with ⟨w₁, w₂, hwne, hwnadj⟩; rcases hex_edge with ⟨u, v, huv⟩
  have htriple : ∃ a x y : V, a ≠ x ∧ a ≠ y ∧ x ≠ y ∧ G.Adj a x ∧ ¬ G.Adj a y := by
    by_cases h1 : w₁ = u
    · subst h1; exact ⟨w₁, v, w₂, huv.ne, hwne, fun h => hwnadj (h ▸ huv), huv, hwnadj⟩
    · by_cases h2 : w₁ = v
      · subst h2
        exact ⟨w₁, u, w₂, huv.ne.symm, hwne, fun h => hwnadj (h ▸ huv.symm), huv.symm, hwnadj⟩
      · by_cases hadj : G.Adj w₁ u
        · exact ⟨w₁, u, w₂, h1, hwne, fun h => hwnadj (h ▸ hadj), hadj, hwnadj⟩
        · exact ⟨u, v, w₁, huv.ne, Ne.symm h1, Ne.symm h2, huv, fun h => hadj h.symm⟩
  rcases htriple with ⟨a, x, y, hax, hay, _, hadj_ax, hnadj_ay⟩
  let R : Set V := ({a, x, y} : Set V)ᶜ
  have hRcard : ((n - 1 : ℕ) : Cardinal.{u}) ≤ #R := by
    have hsplit : #R + #({a, x, y} : Set V) = #V := by
      simpa [R, add_comm] using Cardinal.mk_sum_compl ({a, x, y} : Set V)
    have h3 : #({a, x, y} : Set V) ≤ (3 : Cardinal.{u}) :=
      (Cardinal.mk_insert_le.trans (add_le_add_left Cardinal.mk_insert_le 1)).trans_eq
        (by rw [Cardinal.mk_singleton]; exact_mod_cast (rfl : (1 : ℕ) + 1 + 1 = 3))
    by_contra hlt; have hlt' : #R < ((n - 1 : ℕ) : Cardinal.{u}) := lt_of_not_ge hlt
    rcases Cardinal.lt_aleph0.1 (hlt'.trans Cardinal.natCast_lt_aleph0) with ⟨r, hr⟩
    have hr_lt : r < n - 1 := by rw [hr] at hlt'; exact_mod_cast hlt'
    have hV_le : #V ≤ ((r + 3 : ℕ) : Cardinal.{u}) := by
      rw [← hsplit, hr]; simpa [Nat.cast_add] using add_le_add_right h3 (r : Cardinal.{u})
    have hnat : n + 2 ≤ r + 3 := by exact_mod_cast (hcard.trans hV_le)
    omega
  rcases (Cardinal.le_def _ _).1 (by simpa using hRcard : #(ULift.{u} (Fin (n - 1))) ≤ #R) with ⟨e⟩
  let B : Set V := Set.range (fun k : ULift.{u} (Fin (n - 1)) => (e k).1)
  have ha_notB : a ∉ B := fun ⟨k, hk⟩ => (e k).2 (hk ▸ Or.inl rfl); let A : Set V := insert a B
  have hBcard : #B = ((n - 1 : ℕ) : Cardinal.{u}) := by
    dsimp only [B]; rw [Cardinal.mk_range_eq _ (fun _ _ h => e.injective (Subtype.ext h))]; simp
  have hAcard : #A = (n : Cardinal.{u}) := by
    rw [Cardinal.mk_insert ha_notB, hBcard]; exact_mod_cast Nat.sub_add_cancel hn
  have hqf := hconst A hAcard x y
    (fun h => h.elim (fun h' => hax h'.symm) (fun ⟨k, hk⟩ => (e k).2 (hk ▸ Or.inr (Or.inl rfl))))
    (fun h => h.elim (fun h' => hay h'.symm) (fun ⟨k, hk⟩ => (e k).2 (hk ▸ Or.inr (Or.inr rfl))))
  have hiff := (graphQFType_eq_iff G G ((↑) : A → V) ((↑) : A → V) x y
    (fun _ _ => ⟨Iff.rfl, Iff.rfl⟩)).1 hqf ⟨a, Set.mem_insert a B⟩
  exact hnadj_ay (hiff.2.1 hadj_ax.symm).symm

/-- Remark 4.11 (sharp first-order repair, `main.tex:542–544`): if `1 ≤ n`, `n + 2 ≤ #V`, and
over every `n`-element set `A` all `x, y ∉ A` share the same complete `L_{ω,ω}` 1-type, then `G`
is complete or edgeless. -/
theorem complete_or_edgeless_of_foType_const {V : Type u} (G : SimpleGraph V) {n : ℕ} (hn : 1 ≤ n)
    (hcard : ((n + 2 : ℕ) : Cardinal.{u}) ≤ #V)
    (hconst : ∀ A : Set V, #A = (n : Cardinal.{u}) → ∀ x y : V, x ∉ A → y ∉ A →
      graphFOType G ((↑) : A → V) x = graphFOType G ((↑) : A → V) y) : G = ⊤ ∨ G = ⊥ :=
  complete_or_edgeless_of_qfType_const G hn hcard fun A hA x y hx hy => by
    ext φ; simp only [mem_graphQFType_iff]
    exact and_congr_right fun _ => by
      rw [← formula_mem_graphFOType_iff, ← formula_mem_graphFOType_iff, hconst A hA x y hx hy]

/-! ## Theorem 4.12 (`main.tex:549–558`): Literal Disproofs and Quantifier-Free Repair -/

/-- Literal first-order strong-substructure relation `⪯_n` of Theorem 4.12 (`main.tex:550`). -/
def FOTypeStrong (G : GraphModel.{u}) (n : ℕ) {V : Type u} (N : SimpleGraph V) (S : Set V) :
    Prop :=
  ForbSingle G (N.induce S) ∧ ForbSingle G N ∧
    ∀ A : Set V, A ⊆ S → #A = (n : Cardinal.{u}) → ∀ x : V, FOTypeRealizedIn N A x G.graph → x ∈ S

/-- The class `(Forb(G), ⪯_n)` of Theorem 4.12 with full first-order `L_{ω,ω}` 1-types. -/
def foTypeClass (G : GraphModel.{u}) (n : ℕ) : GraphClass.{u} := ⟨ForbSingle G, FOTypeStrong G n⟩

private lemma formula_realize_relabel_empty {U α : Type*} (H : SimpleGraph U) (h : α → U) (u : U)
    (σ : Language.graph.Sentence) :
    @Language.Formula.Realize Language.graph U H.structure (Option α)
        (σ.relabel Empty.elim) (Option.elim' u h) ↔
      @Language.Sentence.Realize Language.graph U H.structure σ := by
  let _ : Language.graph.Structure U := H.structure
  have hrel := Language.Formula.realize_relabel (φ := σ)
    (g := (Empty.elim : Empty → Option α)) (v := Option.elim' u h)
  rw [show (Option.elim' u h ∘ (Empty.elim : Empty → Option α)) = default from
    funext fun i => Empty.elim i] at hrel; exact hrel

private lemma sentence_iff_of_graphFOType_eq {V W α : Type*} {N : SimpleGraph V} {G : SimpleGraph W}
    {f : α → V} {g : α → W} {x : V} {y : W}
    (heq : graphFOType N f x = graphFOType G g y) (σ : Language.graph.Sentence) :
    @Language.Sentence.Realize Language.graph V N.structure σ ↔
      @Language.Sentence.Realize Language.graph W G.structure σ := by
  let φ : Language.graph.Formula (Option α) := σ.relabel Empty.elim
  have hmem : Language.Formula.equivSentence φ ∈ graphFOType N f x ↔
      Language.Formula.equivSentence φ ∈ graphFOType G g y := by rw [heq]
  rw [formula_mem_graphFOType_iff, formula_mem_graphFOType_iff] at hmem
  exact (formula_realize_relabel_empty N f x σ).symm.trans
    (hmem.trans (formula_realize_relabel_empty G g y σ))

private lemma infinite_of_graphFOType_eq {V W α : Type*} {N : SimpleGraph V} {G : SimpleGraph W}
    {f : α → V} {g : α → W} {x : V} {y : W}
    (heq : graphFOType N f x = graphFOType G g y) [Infinite W] : Infinite V := by
  rw [← Cardinal.aleph0_le_mk_iff]; by_contra hlt
  rcases Cardinal.lt_aleph0.1 (lt_of_not_ge hlt) with ⟨k, hk⟩
  have hG : @Language.Sentence.Realize Language.graph W G.structure
      (Language.Sentence.cardGe Language.graph (k + 1)) := by
    let _ : Language.graph.Structure W := G.structure; rw [Language.Sentence.realize_cardGe]
    exact Cardinal.natCast_lt_aleph0.le.trans (Cardinal.aleph0_le_mk_iff.2 ‹Infinite W›)
  have hle : ((k + 1 : ℕ) : Cardinal) ≤ #V := by
    let _ : Language.graph.Structure V := N.structure
    exact (Language.Sentence.realize_cardGe (L := Language.graph) (k + 1)).1
      ((sentence_iff_of_graphFOType_eq heq _).2 hG)
  rw [hk] at hle; have hk' : k + 1 ≤ k := by exact_mod_cast hle
  omega

/-- Theorem 4.12 (Case A literal disproof, `main.tex:549–554`): for the countably infinite
edgeless graph `G = K̄_{ℵ₀}`, no graph in `Forb(G)` can realize a complete first-order 1-type of
`G`, so `(Forb(G), ⪯_n)` has LST-number `0` (hence `HasLST`). -/
theorem hasLST_foTypeClass_edgeless_aleph0 (n : ℕ) : HasLST (foTypeClass ⟨ULift.{u} ℕ, ⊥⟩ n) := by
  rw [hasLST_iff]; refine ⟨0, ?_⟩; rw [isLSTBound_iff]; intro V N hN A
  refine ⟨A, Set.Subset.rfl, ⟨forbSingle_of_emb hN (induceEmb N A), hN, ?_⟩, by simp⟩
  intro B _ _ x hreal; rcases foTypeRealizedIn_iff.1 hreal with ⟨_, _, heq⟩
  have hinfV : Infinite V := infinite_of_graphFOType_eq heq
  let σ : Language.graph.Sentence :=
    (Language.adj.boundedFormula₂ (.var (.inr 0)) (.var (.inr 1))).not.all.all
  have hN_edgeless : ∀ u v : V, ¬ N.Adj u v :=
    (sentence_iff_of_graphFOType_eq heq σ).2 (fun _ _ h => h)
  exact False.elim (hN.false ⟨⟨fun k => Infinite.natEmbedding V k.down,
    fun _ _ hab => ULift.ext ((Infinite.natEmbedding V).injective hab)⟩,
    fun {_ _} => ⟨hN_edgeless _ _, False.elim⟩⟩)

/-- Theorem 4.12 (Case B literal disproof, `main.tex:549–558`): there exists an infinite graph
`G = K₂ ⊔ K̄_{ℵ₀}` that is neither complete nor edgeless such that `(Forb(G), ⪯_n)` satisfies
`HasLST` under full first-order `L_{ω,ω}` 1-types. -/
theorem hasLST_foTypeClass_edge_plus_edgeless_aleph0 (n : ℕ) :
    ∃ G : GraphModel.{u}, Infinite G.V ∧ G.graph ≠ ⊤ ∧ G.graph ≠ ⊥ ∧ HasLST (foTypeClass G n) := by
  let V₀ : Type u := ULift.{u} ℕ
  let G : SimpleGraph V₀ :=
    { Adj := fun a b => (a.down = 0 ∧ b.down = 1) ∨ (a.down = 1 ∧ b.down = 0)
      symm := ⟨fun _ _ h => h.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩)⟩
      loopless := ⟨fun _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩ }
  refine ⟨⟨V₀, G⟩, inferInstance, ?_, ?_, ?_⟩
  · intro htop; change G = ⊤ at htop
    have h : G.Adj ⟨0⟩ ⟨2⟩ := htop ▸ (by decide : (⊤ : SimpleGraph V₀).Adj ⟨0⟩ ⟨2⟩)
    rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> simp at h
  · intro hbot; change G = ⊥ at hbot
    exact (hbot ▸ (Or.inl ⟨rfl, rfl⟩ : G.Adj ⟨0⟩ ⟨1⟩) : (⊥ : SimpleGraph V₀).Adj ⟨0⟩ ⟨1⟩)
  · rw [hasLST_iff]; refine ⟨0, ?_⟩; rw [isLSTBound_iff]; intro V N hN A
    refine ⟨A, Set.Subset.rfl, ⟨forbSingle_of_emb hN (induceEmb N A), hN, ?_⟩, by simp⟩
    intro B _ _ x hreal; rcases foTypeRealizedIn_iff.1 hreal with ⟨_, _, heq⟩
    have hinfV : Infinite V := infinite_of_graphFOType_eq heq
    let v : Fin 4 → Language.graph.Term (Empty ⊕ Fin 4) := fun i => .var (.inr i)
    let σ : Language.graph.Sentence :=
      ((Language.adj.boundedFormula₂ (.var (.inr 0)) (.var (.inr 1))) ⊓
        ((Language.adj.boundedFormula₂ (v 2) (v 3)).imp
          (((v 2).bdEqual (v 0) ⊓ (v 3).bdEqual (v 1)) ⊔
            ((v 2).bdEqual (v 1) ⊓ (v 3).bdEqual (v 0)))).all.all).ex.ex
    have hσ_iff : ∀ {U : Type u} (H : SimpleGraph U),
        @Language.Sentence.Realize Language.graph U H.structure σ ↔
          ∃ u₀ v₀ : U, H.Adj u₀ v₀ ∧
            ∀ w z : U, H.Adj w z → (w = u₀ ∧ z = v₀) ∨ (w = v₀ ∧ z = u₀) := fun {U} H => by
      let _ : Language.graph.Structure U := H.structure
      have hrel : ∀ x y : U,
          @Language.Structure.RelMap Language.graph U H.structure 2 Language.adj ![x, y] ↔
            H.Adj x y := fun _ _ => Iff.rfl
      simp [σ, v, Language.Sentence.Realize, Language.Formula.Realize, Fin.snoc, hrel]
    have hG : @Language.Sentence.Realize Language.graph V₀ G.structure σ :=
      (hσ_iff G).2 ⟨⟨0⟩, ⟨1⟩, Or.inl ⟨rfl, rfl⟩, fun _ _ h =>
        h.elim (fun ⟨h1, h2⟩ => Or.inl ⟨ULift.ext h1, ULift.ext h2⟩)
          (fun ⟨h1, h2⟩ => Or.inr ⟨ULift.ext h1, ULift.ext h2⟩)⟩
    rcases (hσ_iff N).1 ((sentence_iff_of_graphFOType_eq heq σ).2 hG) with ⟨u₀, v₀, huv, huniq⟩
    have hrest : {w : V | w ≠ u₀ ∧ w ≠ v₀} = ({u₀, v₀} : Set V)ᶜ := by ext w; simp [not_or]
    have hinfRest : Infinite ({w : V | w ≠ u₀ ∧ w ≠ v₀} : Set V) := by
      rw [Set.infinite_coe_iff, hrest]; exact Set.Finite.infinite_compl (Set.toFinite _)
    let rE := Infinite.natEmbedding ({w : V | w ≠ u₀ ∧ w ≠ v₀} : Set V)
    have hnoG : ∀ {a b : ℕ}, (a = 0 ∧ b = 1 → False) → (a = 1 ∧ b = 0 → False) →
        ¬ G.Adj ⟨a⟩ ⟨b⟩ := fun h1 h2 h => h.elim h1 h2
    exact False.elim (hN.false
      { toFun := fun k => match k.down with | 0 => u₀ | 1 => v₀ | m + 2 => (rE m).1
        inj' := fun ⟨a⟩ ⟨b⟩ hab => ULift.ext <| match a, b with
          | 0, 0 | 1, 1 => rfl
          | 0, 1 => absurd hab huv.ne | 1, 0 => absurd hab.symm huv.ne
          | 0, m + 2 => absurd hab.symm (rE m).2.1 | m + 2, 0 => absurd hab (rE m).2.1
          | 1, m + 2 => absurd hab.symm (rE m).2.2 | m + 2, 1 => absurd hab (rE m).2.2
          | m + 2, k + 2 => congrArg (· + 2) (rE.injective (Subtype.ext hab))
        map_rel_iff' := fun {a b} => by
          rcases a with ⟨a⟩; rcases b with ⟨b⟩; match a, b with
          | 0, 1 => exact ⟨fun _ => Or.inl ⟨rfl, rfl⟩, fun _ => huv⟩
          | 1, 0 => exact ⟨fun _ => Or.inr ⟨rfl, rfl⟩, fun _ => huv.symm⟩
          | 0, 0 | 1, 1 => exact ⟨fun h => False.elim (N.loopless.irrefl _ h),
              fun h => False.elim (hnoG (by omega) (by omega) h)⟩
          | 0, m + 2 | 1, m + 2 =>
            exact ⟨fun h => (huniq _ _ h).elim (fun ⟨_, h2⟩ => absurd h2 (rE m).2.2)
              (fun ⟨_, h2⟩ => absurd h2 (rE m).2.1),
              fun h => False.elim (hnoG (by omega) (by omega) h)⟩
          | m + 2, 0 | m + 2, 1 | m + 2, _ + 2 =>
            exact ⟨fun h => (huniq _ _ h).elim (fun ⟨h1, _⟩ => absurd h1 (rE m).2.1)
              (fun ⟨h1, _⟩ => absurd h1 (rE m).2.2),
              fun h => False.elim (hnoG (by omega) (by omega) h)⟩ })

/-- Quantifier-free strong-substructure relation `⪯_n^{qf}` (sharp repair of Theorem 4.12). -/
def QFTypeStrong (G : GraphModel.{u}) (n : ℕ) {V : Type u} (N : SimpleGraph V) (S : Set V) :
    Prop :=
  ForbSingle G (N.induce S) ∧ ForbSingle G N ∧
    ∀ A : Set V, A ⊆ S → #A = (n : Cardinal.{u}) → ∀ x : V, QFTypeRealizedIn N A x G.graph → x ∈ S

/-- The class `(Forb(G), ⪯_n^{qf})` repairing Theorem 4.12 with quantifier-free 1-types. -/
def qfTypeClass (G : GraphModel.{u}) (n : ℕ) : GraphClass.{u} := ⟨ForbSingle G, QFTypeStrong G n⟩

private lemma finset_card_le_add_one_of_right_le_one {W : Type u} {n : ℕ}
    (K : Finset (ULift.{u} (Fin n) ⊕ W))
    (hKR : (K.filter fun z => z.isRight = true).card ≤ 1) : K.card ≤ n + 1 := by
  classical
  have hsub : K.filter (fun z => z.isLeft = true) ⊆
      Finset.univ.image (fun i : Fin n => Sum.inl ⟨i⟩) := fun z hz => by
    cases z with
    | inl i => exact Finset.mem_image.2 ⟨i.down, Finset.mem_univ _, rfl⟩
    | inr _ => simp at hz
  have hKL : (K.filter fun z => z.isLeft = true).card ≤ n :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  have hpart := Finset.card_filter_add_card_filter_not (s := K)
    (fun z : ULift.{u} (Fin n) ⊕ W => z.isLeft = true)
  have heq : K.filter (fun z : ULift.{u} (Fin n) ⊕ W => ¬ z.isLeft = true) =
      K.filter (fun z => z.isRight = true) := by ext z; cases z <;> simp
  rw [heq] at hpart; omega

/-- Theorem 4.12 (sharp quantifier-free repair, `main.tex:549–558`): for every `n : ℕ` and every
infinite graph `G`, `(Forb(G), ⪯_n^{qf})` has no Löwenheim–Skolem–Tarski number. -/
theorem not_hasLST_qfTypeClass {G : GraphModel.{u}} (hinf : Infinite G.V) (n : ℕ) :
    ¬ HasLST (qfTypeClass G n) := by
  classical
  intro hLST; rw [hasLST_iff] at hLST; rcases hLST with ⟨θ, hθ⟩; rw [isLSTBound_iff] at hθ
  let μ : Cardinal.{u} := Order.succ (max ℵ₀ (θ + (n : Cardinal.{u})))
  have hμ_gt : θ + (n : Cardinal.{u}) < μ := lt_of_le_of_lt (le_max_right _ _) (Order.lt_succ _)
  let W : Type u := μ.ord.ToType; let f := Infinite.natEmbedding G.V
  let R : ℕ := (2 * n + 2).choose (n + 1)
  let g : Fin R ↪ G.V := ⟨fun i => f i.1, fun _ _ h => Fin.ext (f.injective h)⟩
  have hRle : (n + 2 + (n + 2) - 2).choose (n + 2 - 1) ≤ Nat.card (Fin R) := by
    rw [show n + 2 + (n + 2) - 2 = 2 * n + 2 by omega, show n + 2 - 1 = n + 1 by omega,
      Nat.card_fin]
  have hRamsey := SimpleGraph.exists_isNClique_or_isNIndepSet (G.graph.comap g)
    (s := n + 2) (t := n + 2) (by omega) (by omega) hRle
  let V : Type u := ULift.{u} (Fin n) ⊕ W; let A : Set V := Set.range Sum.inl
  have hA_card : #A = (n : Cardinal.{u}) := by rw [Cardinal.mk_range_eq _ Sum.inl_injective]; simp
  have hcard_V : μ ≤ #V :=
    (show #W = μ by simp [W, Cardinal.mk_toType]) ▸ Cardinal.mk_le_of_injective Sum.inr_injective
  let mkN (completeRight : Bool) : SimpleGraph V :=
    { Adj := fun p q => match p, q with
        | .inl i, .inl j => G.graph.Adj (f i.down.1) (f j.down.1)
        | .inl i, .inr _ => G.graph.Adj (f i.down.1) (f n)
        | .inr _, .inl j => G.graph.Adj (f n) (f j.down.1)
        | .inr w₁, .inr w₂ => completeRight = true ∧ w₁ ≠ w₂
      symm := ⟨fun p q h => by cases p <;> cases q <;> first | exact h.symm | exact ⟨h.1, h.2.symm⟩⟩
      loopless := ⟨fun p h => by
        cases p with | inl _ => exact G.graph.loopless.irrefl _ h | inr _ => exact h.2 rfl⟩ }
  have mk_contra : ∀ (b : Bool), ForbSingle G (mkN b) → False := fun b hN => by
    rcases hθ (mkN b) hN A with ⟨S, hAS, hSstrong, hScard⟩
    let hA_emb : (mkN b).induce A ↪g G.graph :=
      { toFun := fun z => f z.2.choose.down.1
        inj' := fun a b' hab => Subtype.ext (by
          rw [← a.2.choose_spec, ← b'.2.choose_spec]
          exact congrArg Sum.inl (ULift.ext (Fin.ext (f.injective hab))))
        map_rel_iff' := fun {a b'} => by
          change G.graph.Adj (f a.2.choose.down.1) (f b'.2.choose.down.1) ↔ (mkN b).Adj a.1 b'.1
          conv_rhs => rw [← a.2.choose_spec, ← b'.2.choose_spec] }
    have hSuniv : S = Set.univ := by
      ext z; simp only [Set.mem_univ, iff_true]; cases z with
      | inl i => exact hAS ⟨i, rfl⟩
      | inr w =>
        refine hSstrong.2.2 A hAS hA_card (.inr w) (qfTypeRealizedIn_iff.2 ⟨hA_emb, f n, ?_⟩)
        rw [graphQFType_eq_iff (mkN b) G.graph ((↑) : A → V) (fun a => hA_emb a) (.inr w) (f n)
          (fun _ _ => ⟨Subtype.val_injective.eq_iff.trans hA_emb.injective.eq_iff.symm,
            hA_emb.map_rel_iff.symm⟩)]
        intro a; have ha := a.2.choose_spec
        refine ⟨⟨(fun heq => by rw [← ha] at heq; cases heq),
          fun heq => absurd (f.injective heq) (ne_of_gt a.2.choose.down.2)⟩, ?_⟩
        conv_lhs => rw [← ha]
        rfl
    rw [hSuniv, Cardinal.mk_univ, hA_card] at hScard
    exact not_le_of_gt hμ_gt (hcard_V.trans hScard)
  have mk_card_contra : ∀ {b : Bool} (S : Finset (Fin R)) (hS : S.card = n + 2)
      (e : G.graph ↪g mkN b),
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → (e (g i)).isRight = true → (e (g j)).isRight = true → False) →
      False := fun S hS e hno => by
    let K : Finset V := S.image (e ∘ g)
    have hKcard : K.card = n + 2 := by
      rw [Finset.card_image_of_injective S (e.injective.comp g.injective), hS]
    have hKR : (K.filter fun z => z.isRight = true).card ≤ 1 :=
      Finset.card_le_one.2 fun a ha b hb => by
        by_contra hab
        rcases Finset.mem_image.1 (Finset.mem_filter.1 ha).1 with ⟨i, hi, rfl⟩
        rcases Finset.mem_image.1 (Finset.mem_filter.1 hb).1 with ⟨j, hj, rfl⟩
        exact hno i hi j hj (fun h => hab (by rw [h]))
          (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2
    have := finset_card_le_add_one_of_right_le_one K hKR; omega
  rcases hRamsey with ⟨C, hC⟩ | ⟨I, hI⟩
  · refine mk_contra false ⟨fun e => mk_card_contra C hC.card_eq e fun i hi j hj hij hri hrj => ?_⟩
    have hadj := e.map_rel_iff.2 (hC.isClique (Finset.mem_coe.2 hi) (Finset.mem_coe.2 hj) hij)
    cases ha' : e (g i) <;> cases hb' : e (g j) <;> simp [ha', hb', mkN] at hri hrj hadj
  · refine mk_contra true ⟨fun e => mk_card_contra I hI.card_eq e fun i hi j hj hij hri hrj => ?_⟩
    have hnadj : ¬ (mkN true).Adj (e (g i)) (e (g j)) := fun hadj =>
      hI.isIndepSet (Finset.mem_coe.2 hi) (Finset.mem_coe.2 hj) hij (e.map_rel_iff.1 hadj)
    have hne : e (g i) ≠ e (g j) := fun h => hij (g.injective (e.injective h))
    cases ha' : e (g i) with
    | inl _ => simp [ha'] at hri
    | inr w₁ => cases hb' : e (g j) with
      | inl _ => simp [hb'] at hrj
      | inr w₂ => exact hnadj (by rw [ha', hb']; exact ⟨rfl, fun h => hne (by rw [ha', hb', h])⟩)

end

end Papers.arxiv_2311_09801
