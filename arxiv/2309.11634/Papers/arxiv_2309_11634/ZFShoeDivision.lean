module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Lutz, "Conway and Doyle Can Divide
   by Three, But I Can't", arXiv:2309.11634, https://arxiv.org/abs/2309.11634, DOI:
   https://doi.org/10.1007/s00283-023-10296-0. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_11634.ZFCancellation

/-!
# Choice-Free Shoe Division and First-Order Provability in `zfTheory`

Internal `ZF` formalization of the choice-free Doyle--Qiu short-sequence cancellation theorem
(`zf_shortSeq_cancel`), Theorem 1 (`zf_shoeDivision`, `models_shoeDivisionOmegaSentence`,
`provable_shoeDivisionOmega`, `provable_shoeDivision`), and the backward direction of Theorem 3
(`zf_mulEqRepeatedAdd_imp_sockDivision`, `provable_mulEqRepeatedAdd_imp_sockDivision`) inside any
model `M` of `zfTheory` and syntactically in `zfTheory`.

## Source correspondence

- `conway_dividing.tex`:
  - Theorem 1 (`thm-shoe_division`, lines 55--58): `zf_shoeDivision`,
    `models_shoeDivisionOmegaSentence`, `provable_shoeDivisionOmega`, `provable_shoeDivision`.
  - Theorem 3 backward direction (`thm-sock_multiplication`, lines 202--206):
    `zf_mulEqRepeatedAdd_imp_sockDivision`, `provable_mulEqRepeatedAdd_imp_sockDivision`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_11634

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula

/-! ### 1. Substitution, Function Builders, and Product/Sum Helpers -/

section Helpers

private abbrev BF := Language.setTheory.BoundedFormula Empty
private abbrev TermS := Language.setTheory.Term
private def kp {k : ℕ} (t₀ t₁ t₂ : TermS (Empty ⊕ Fin k)) : BF k :=
  isKuratowskiPairFormula.substBound ![t₀, t₁, t₂]
private def hp {k : ℕ} (t₀ t₁ t₂ : TermS (Empty ⊕ Fin k)) : BF k :=
  hasPairFormula.substBound ![t₀, t₁, t₂]

private lemma fin_snoc_empty {α : Type*} (b : α) : Fin.snoc ![] b = ![b] := by
  ext i; fin_cases i; rfl
private lemma fin_snoc_cons {α : Type*} {n : ℕ} (a : α) (v : Fin n → α) (b : α) :
    Fin.snoc (Matrix.vecCons a v) b = Matrix.vecCons a (Fin.snoc v b) := by
  ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [Fin.snoc_last, ← Fin.succ_last, Matrix.cons_val_succ, Fin.snoc_last]
  · rw [Fin.snoc_castSucc]; refine Fin.cases rfl (fun k ↦ ?_) j; simp

private lemma rbvar {M : Type*} [Language.setTheory.Structure M] {k : ℕ} (xs : Fin k → M)
    (i : Fin k) :
    (&i : TermS (Empty ⊕ Fin k)).realize (Sum.elim Empty.elim xs) = xs i := rfl

private lemma rsubst {M : Type*} [Language.setTheory.Structure M] {k m : ℕ} (φ : BF m)
    (ts : Fin m → TermS (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ts).Realize Empty.elim xs ↔
      φ.Realize Empty.elim (fun i ↦ (ts i).realize (Sum.elim Empty.elim xs)) :=
  realize_substBound _ _ _ _

private lemma comp_vecCons {α β : Type*} {n : ℕ} (f : α → β) (a : α) (v : Fin n → α) :
    (fun i ↦ f (Matrix.vecCons a v i)) = Matrix.vecCons (f a) (fun i ↦ f (v i)) := by
  ext i; exact Fin.cases rfl (fun _ ↦ rfl) i

private lemma comp_vecEmpty {α β : Type*} (f : α → β) (v : Fin 0 → α) :
    (fun i ↦ f (v i)) = ![] := Subsingleton.elim _ _

private lemma rkp {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (t₀ t₁ t₂ : TermS (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (kp t₀ t₁ t₂).Realize Empty.elim xs ↔ PairM (t₀.realize (Sum.elim Empty.elim xs))
      (t₁.realize (Sum.elim Empty.elim xs)) (t₂.realize (Sum.elim Empty.elim xs)) := by
  rw [kp, rsubst, comp_vecCons, comp_vecCons, comp_vecCons, comp_vecEmpty, pairM_iff_realize]

private lemma rhp {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (t₀ t₁ t₂ : TermS (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (hp t₀ t₁ t₂).Realize Empty.elim xs ↔ HasPairM (t₀.realize (Sum.elim Empty.elim xs))
      (t₁.realize (Sum.elim Empty.elim xs)) (t₂.realize (Sum.elim Empty.elim xs)) := by
  rw [hp, rsubst, comp_vecCons, comp_vecCons, comp_vecCons, comp_vecEmpty, hasPairM_iff_realize]

end Helpers

section Builders
variable {M : Type*} [Language.setTheory.Structure M] [hM : M ⊨ zfTheory]

private lemma zf_inj_of_unique {k : ℕ} (φ : BF (k + 2)) (p : Fin k → M) (A B : M)
    (huniq : ∀ a : M, RelMem a A →
      ∃! b : M, RelMem b B ∧ φ.Realize Empty.elim (Fin.snoc (Fin.snoc p a) b))
    (hinj : ∀ a₁ a₂ b : M, RelMem a₁ A → RelMem a₂ A → RelMem b B →
      φ.Realize Empty.elim (Fin.snoc (Fin.snoc p a₁) b) →
      φ.Realize Empty.elim (Fin.snoc (Fin.snoc p a₂) b) → a₁ = a₂) :
    ∃ f : M, InjM A B f := by
  obtain ⟨f, hf, hhas⟩ := zf_func_of_unique φ p A B huniq
  exact ⟨f, (injM_iff A B f).mpr ⟨hf, fun a₁ ha₁ a₂ ha₂ b hb h1 h2 ↦
    hinj a₁ a₂ b ha₁ ha₂ hb ((hhas a₁ b ha₁ hb).mp h1) ((hhas a₂ b ha₂ hb).mp h2)⟩⟩

private lemma zf_inj_refl (A : M) : ∃ f : M, InjM A A f := by
  obtain ⟨f, hf⟩ := (equinM_iff A A).mp (zf_bij_refl A); exact ⟨f, hf.injM⟩

private lemma zf_inj_split_subset {A A₀ A₁ z0 z1 S : M}
    (hdiff : ∀ z : M, RelMem z A₁ ↔ RelMem z A ∧ ¬ RelMem z A₀)
    (hS : DisjointSumM A₁ A₀ z0 z1 S) : ∃ f : M, InjM A S f := by
  have hS' := (disjointSumM_iff A₁ A₀ z0 z1 S).mp hS
  let φ : BF 5 :=
    (memFormula (&3) (&0) ⊓ kp (&2) (&3) (&4)) ⊔
    (∼(memFormula (&3) (&0)) ⊓ kp (&1) (&3) (&4))
  have hφ (x y : M) : φ.Realize Empty.elim (Fin.snoc (Fin.snoc ![A₀, z0, z1] x) y) ↔
      (RelMem x A₀ ∧ PairM z1 x y) ∨ (¬ RelMem x A₀ ∧ PairM z0 x y) := by
    simp only [φ, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
      BoundedFormula.realize_not, realize_memFormula, rkp, fin_snoc_empty, fin_snoc_cons, rbvar,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← relMem_iff]
  refine zf_inj_of_unique φ ![A₀, z0, z1] A S (fun a ha ↦ ?_) (fun a₁ a₂ y _ _ _ h1 h2 ↦ ?_)
  · by_cases ha0 : RelMem a A₀
    · obtain ⟨y, hy⟩ := zf_pair z1 a
      refine ⟨y, ⟨(hS'.2.2.2 y).mpr (.inr ⟨a, ha0, hy⟩), (hφ a y).mpr (.inl ⟨ha0, hy⟩)⟩,
        fun y' ⟨_, hy'⟩ ↦ ?_⟩
      rcases (hφ a y').mp hy' with ⟨_, hpy'⟩ | ⟨hn0, _⟩
      · exact zf_pair_uniq hpy' hy
      · exact (hn0 ha0).elim
    · obtain ⟨y, hy⟩ := zf_pair z0 a
      refine ⟨y, ⟨(hS'.2.2.2 y).mpr (.inl ⟨a, (hdiff a).mpr ⟨ha, ha0⟩, hy⟩),
        (hφ a y).mpr (.inr ⟨ha0, hy⟩)⟩, fun y' ⟨_, hy'⟩ ↦ ?_⟩
      rcases (hφ a y').mp hy' with ⟨h0, _⟩ | ⟨_, hpy'⟩
      · exact (ha0 h0).elim
      · exact zf_pair_uniq hpy' hy
  · rcases (hφ a₁ y).mp h1 with ⟨_, hp1⟩ | ⟨_, hp1⟩ <;>
      rcases (hφ a₂ y).mp h2 with ⟨_, hp2⟩ | ⟨_, hp2⟩
    · exact (zf_pair_inj hp1 hp2).2
    · exact (hS'.2.2.1 (zf_pair_inj hp2 hp1).1).elim
    · exact (hS'.2.2.1 (zf_pair_inj hp1 hp2).1).elim
    · exact (zf_pair_inj hp1 hp2).2

private lemma zf_inj_prod_map {A₁ A₂ B₁ B₂ f g P₁ P₂ : M}
    (hf : InjM A₁ A₂ f) (hg : InjM B₁ B₂ g) (hP₁ : ProdM A₁ B₁ P₁) (hP₂ : ProdM A₂ B₂ P₂) :
    ∃ h : M, InjM P₁ P₂ h := by
  have h1 := (prodM_iff A₁ B₁ P₁).mp hP₁; have h2 := (prodM_iff A₂ B₂ P₂).mp hP₂
  have hf' := (injM_iff A₁ A₂ f).mp hf; have hfF := (funcOnM_iff A₁ A₂ f).mp hf'.1
  have hg' := (injM_iff B₁ B₂ g).mp hg; have hgF := (funcOnM_iff B₁ B₂ g).mp hg'.1
  let ψ : BF 8 := bdExMem (&0) (bdExMem (&1) (bdExMem (&2) (bdExMem (&3)
    (kp (&8) (&9) (&6) ⊓ hp (&4) (&8) (&10) ⊓ hp (&5) (&9) (&11) ⊓ kp (&10) (&11) (&7)))))
  have hψ (x y : M) :
      ψ.Realize Empty.elim (Fin.snoc (Fin.snoc ![A₁, B₁, A₂, B₂, f, g] x) y) ↔
      ∃ a₁ : M, RelMem a₁ A₁ ∧ ∃ b₁ : M, RelMem b₁ B₁ ∧ ∃ a₂ : M, RelMem a₂ A₂ ∧
        ∃ b₂ : M, RelMem b₂ B₂ ∧ PairM a₁ b₁ x ∧ HasPairM f a₁ a₂ ∧ HasPairM g b₁ b₂ ∧
        PairM a₂ b₂ y := by
    simp only [ψ, realize_bdExMem, BoundedFormula.realize_inf, rkp, rhp, fin_snoc_empty,
      fin_snoc_cons, rbvar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ← relMem_iff, and_assoc]
  refine zf_inj_of_unique ψ ![A₁, B₁, A₂, B₂, f, g] P₁ P₂ (fun x hx ↦ ?_)
    (fun x₁ x₂ y _ _ _ h1' h2' ↦ ?_)
  · obtain ⟨a₁, ha₁, b₁, hb₁, hpx⟩ := h1.2 x hx
    obtain ⟨a₂, ha₂, hfa⟩ := hfF.2.1 a₁ ha₁; obtain ⟨b₂, hb₂, hgb⟩ := hgF.2.1 b₁ hb₁
    obtain ⟨y, hy⟩ := zf_pair a₂ b₂
    refine ⟨y, ⟨relMem_of_hasPair (h2.1 a₂ ha₂ b₂ hb₂) hy,
      (hψ x y).mpr ⟨a₁, ha₁, b₁, hb₁, a₂, ha₂, b₂, hb₂, hpx, hfa, hgb, hy⟩⟩,
      fun y' ⟨_, hy'⟩ ↦ ?_⟩
    obtain ⟨_, _, _, _, a₂', ha₂', b₂', hb₂', hpx', hfa', hgb', hpy'⟩ := (hψ x y').mp hy'
    obtain ⟨rfl, rfl⟩ := zf_pair_inj hpx hpx'
    rw [hfF.2.2 a₁ ha₁ a₂' ha₂' a₂ ha₂ hfa' hfa,
      hgF.2.2 b₁ hb₁ b₂' hb₂' b₂ hb₂ hgb' hgb] at hpy'
    exact zf_pair_uniq hpy' hy
  · obtain ⟨a₁, ha₁, b₁, hb₁, a₂, ha₂, b₂, hb₂, hpx₁, hf₁, hg₁, hpy₁⟩ := (hψ x₁ y).mp h1'
    obtain ⟨a₁', ha₁', b₁', hb₁', a₂', ha₂', b₂', hb₂', hpx₂, hf₂, hg₂, hpy₂⟩ := (hψ x₂ y).mp h2'
    obtain ⟨rfl, rfl⟩ := zf_pair_inj hpy₁ hpy₂
    rw [hf'.2 a₁ ha₁ a₁' ha₁' a₂ ha₂ hf₁ hf₂, hg'.2 b₁ hb₁ b₁' hb₁' b₂ hb₂ hg₁ hg₂] at hpx₁
    exact zf_pair_uniq hpx₁ hpx₂

end Builders

/-! ### 2. Doyle--Qiu Short-Sequence Predicates and Formulas -/

section ShortSeqDefs
variable {M : Type*} [Language.setTheory.Structure M]

private def AppAtM (g i a j b : M) : Prop :=
  ∃ p q : M, PairM i a p ∧ PairM j b q ∧ HasPairM g p q

private def HasSpadeAtM (A e₀ g i b : M) : Prop :=
  ∃ a : M, RelMem a A ∧ AppAtM g e₀ a i b

private def IsLeftmostSpadeM (nM A e₀ g b j₀ : M) : Prop :=
  RelMem j₀ nM ∧ HasSpadeAtM A e₀ g j₀ b ∧
    ∀ j : M, RelMem j j₀ → ¬ HasSpadeAtM A e₀ g j b

private def SpotSwapPairM (nM A e₀ g x y : M) : Prop :=
  ∃ i b i' : M, PairM i b x ∧ PairM i' b y ∧
    ((¬ HasSpadeAtM A e₀ g e₀ b ∧ ∃ j₀ : M, IsLeftmostSpadeM nM A e₀ g b j₀ ∧
      ((i = e₀ ∧ i' = j₀) ∨ (i = j₀ ∧ i' = e₀) ∨ (i ≠ e₀ ∧ i ≠ j₀ ∧ i' = i))) ∨
     ((HasSpadeAtM A e₀ g e₀ b ∨ ¬ ∃ j : M, RelMem j nM ∧ HasSpadeAtM A e₀ g j b) ∧ i' = i))

private def ShapeUpPairM (nM A PB e₀ g x z : M) : Prop :=
  ∃ y : M, RelMem y PB ∧ HasPairM g x y ∧ SpotSwapPairM nM A e₀ g y z

private def CardSwapPairM (A B e₀ g x y : M) : Prop :=
  ∃ s a s' a' : M, PairM s a x ∧ PairM s' a' y ∧
    ((s = e₀ ∧ ∃ i b : M, AppAtM g e₀ a i b ∧
      ((i = e₀ ∧ s' = s ∧ a' = a) ∨
       (i ≠ e₀ ∧ HasSpadeAtM A e₀ g e₀ b ∧ s' = i ∧ AppAtM g e₀ a' e₀ b) ∨
       (i ≠ e₀ ∧ ¬ HasSpadeAtM A e₀ g e₀ b ∧ s' = s ∧ a' = a))) ∨
     (s ≠ e₀ ∧
      ((∃ b : M, RelMem b B ∧ ∃ a₀ : M, RelMem a₀ A ∧
          AppAtM g e₀ a e₀ b ∧ AppAtM g e₀ a₀ s b ∧ s' = e₀ ∧ a' = a₀) ∨
       ((¬ ∃ b : M, RelMem b B ∧ ∃ a₀ : M, RelMem a₀ A ∧
          AppAtM g e₀ a e₀ b ∧ AppAtM g e₀ a₀ s b) ∧ s' = s ∧ a' = a))))

private def ShipOutPairM (A B PA e₀ g x z : M) : Prop :=
  ∃ y : M, RelMem y PA ∧ CardSwapPairM A B e₀ g x y ∧ HasPairM g y z

private def ShapeUpRelM (nM A PA PB e₀ g h : M) : Prop :=
  ∀ x : M, RelMem x PA → ∀ z : M, RelMem z PB →
    (HasPairM h x z ↔ ShapeUpPairM nM A PB e₀ g x z)

private def ShipOutRelM (A B PA PB e₀ g g' : M) : Prop :=
  ∀ x : M, RelMem x PA → ∀ z : M, RelMem z PB →
    (HasPairM g' x z ↔ ShipOutPairM A B PA e₀ g x z)

private def HasSeqAtM (F k i a j b : M) : Prop :=
  ∃ g : M, HasPairM F k g ∧ AppAtM g i a j b

end ShortSeqDefs

section ShortSeqFormulas

private def appAtFormula : BF 5 :=
  ∃' ∃' (kp (&1) (&2) (&5) ⊓ kp (&3) (&4) (&6) ⊓ hp (&0) (&5) (&6))
private def appAt {k : ℕ} (tg ti ta tj tb : TermS (Empty ⊕ Fin k)) : BF k :=
  appAtFormula.substBound ![tg, ti, ta, tj, tb]

private lemma rappAt {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (tg ti ta tj tb : TermS (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (appAt tg ti ta tj tb).Realize Empty.elim xs ↔
      AppAtM (tg.realize (Sum.elim Empty.elim xs)) (ti.realize (Sum.elim Empty.elim xs))
        (ta.realize (Sum.elim Empty.elim xs)) (tj.realize (Sum.elim Empty.elim xs))
        (tb.realize (Sum.elim Empty.elim xs)) := by
  rw [appAt, rsubst, comp_vecCons, comp_vecCons, comp_vecCons, comp_vecCons, comp_vecCons,
    comp_vecEmpty]
  simp only [appAtFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf, rkp, rhp,
    fin_snoc_empty, fin_snoc_cons, rbvar, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, AppAtM, and_assoc]

private def hasSpadeAtFormula : BF 5 :=
  bdExMem (&0) (appAt (&2) (&1) (&5) (&3) (&4))
private def hasSpadeAtF {k : ℕ} (tA te₀ tg ti tb : TermS (Empty ⊕ Fin k)) : BF k :=
  hasSpadeAtFormula.substBound ![tA, te₀, tg, ti, tb]

private lemma rhasSpadeAt {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (tA te₀ tg ti tb : TermS (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (hasSpadeAtF tA te₀ tg ti tb).Realize Empty.elim xs ↔
      HasSpadeAtM (tA.realize (Sum.elim Empty.elim xs)) (te₀.realize (Sum.elim Empty.elim xs))
        (tg.realize (Sum.elim Empty.elim xs)) (ti.realize (Sum.elim Empty.elim xs))
        (tb.realize (Sum.elim Empty.elim xs)) := by
  rw [hasSpadeAtF, rsubst, comp_vecCons, comp_vecCons, comp_vecCons, comp_vecCons, comp_vecCons,
    comp_vecEmpty]
  simp only [hasSpadeAtFormula, realize_bdExMem, rappAt, fin_snoc_empty, fin_snoc_cons, rbvar,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← relMem_iff, HasSpadeAtM]

private def isLeftmostSpadeFormula : BF 6 :=
  memFormula (&5) (&0) ⊓ hasSpadeAtF (&1) (&2) (&3) (&5) (&4) ⊓
    bdAllMem (&5) (∼(hasSpadeAtF (&1) (&2) (&3) (&6) (&4)))
private def isLeftmostSpadeF {k : ℕ} (tnM tA te₀ tg tb tj₀ : TermS (Empty ⊕ Fin k)) : BF k :=
  isLeftmostSpadeFormula.substBound ![tnM, tA, te₀, tg, tb, tj₀]

private lemma risLeftmostSpade {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (tnM tA te₀ tg tb tj₀ : TermS (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (isLeftmostSpadeF tnM tA te₀ tg tb tj₀).Realize Empty.elim xs ↔
      IsLeftmostSpadeM (tnM.realize (Sum.elim Empty.elim xs))
        (tA.realize (Sum.elim Empty.elim xs)) (te₀.realize (Sum.elim Empty.elim xs))
        (tg.realize (Sum.elim Empty.elim xs)) (tb.realize (Sum.elim Empty.elim xs))
        (tj₀.realize (Sum.elim Empty.elim xs)) := by
  rw [isLeftmostSpadeF, rsubst, comp_vecCons, comp_vecCons, comp_vecCons, comp_vecCons,
    comp_vecCons, comp_vecCons, comp_vecEmpty]
  simp only [isLeftmostSpadeFormula, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    realize_memFormula, realize_bdAllMem, rhasSpadeAt, fin_snoc_empty, fin_snoc_cons, rbvar,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← relMem_iff, IsLeftmostSpadeM,
    and_assoc]

private def spotSwapPairFormula : BF 6 :=
  ∃' ∃' ∃' (kp (&6) (&7) (&4) ⊓ kp (&8) (&7) (&5) ⊓
    ((∼(hasSpadeAtF (&1) (&2) (&3) (&2) (&7)) ⊓
      ∃' (isLeftmostSpadeF (&0) (&1) (&2) (&3) (&7) (&9) ⊓
        (((&6 =' &2) ⊓ (&8 =' &9)) ⊔ ((&6 =' &9) ⊓ (&8 =' &2)) ⊔
         (∼(&6 =' &2) ⊓ ∼(&6 =' &9) ⊓ (&8 =' &6))))) ⊔
     ((hasSpadeAtF (&1) (&2) (&3) (&2) (&7) ⊔
       ∼(bdExMem (&0) (hasSpadeAtF (&1) (&2) (&3) (&9) (&7)))) ⊓ (&8 =' &6))))
private def spotSwapPairF {k : ℕ} (tnM tA te₀ tg tx ty : TermS (Empty ⊕ Fin k)) : BF k :=
  spotSwapPairFormula.substBound ![tnM, tA, te₀, tg, tx, ty]

private lemma rspotSwapPair {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (tnM tA te₀ tg tx ty : TermS (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (spotSwapPairF tnM tA te₀ tg tx ty).Realize Empty.elim xs ↔
      SpotSwapPairM (tnM.realize (Sum.elim Empty.elim xs))
        (tA.realize (Sum.elim Empty.elim xs)) (te₀.realize (Sum.elim Empty.elim xs))
        (tg.realize (Sum.elim Empty.elim xs)) (tx.realize (Sum.elim Empty.elim xs))
        (ty.realize (Sum.elim Empty.elim xs)) := by
  rw [spotSwapPairF, rsubst, comp_vecCons, comp_vecCons, comp_vecCons, comp_vecCons,
    comp_vecCons, comp_vecCons, comp_vecEmpty]
  simp only [spotSwapPairFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_sup, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
    realize_bdExMem, rkp, rhasSpadeAt, risLeftmostSpade, fin_snoc_empty, fin_snoc_cons, rbvar,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← relMem_iff, SpotSwapPairM,
    ne_eq, or_assoc, and_assoc]

private def shapeUpPairFormula : BF 7 :=
  bdExMem (&2) (hp (&4) (&5) (&7) ⊓ spotSwapPairF (&0) (&1) (&3) (&4) (&7) (&6))
private def shapeUpPairF {k : ℕ} (tnM tA tPB te₀ tg tx tz : TermS (Empty ⊕ Fin k)) : BF k :=
  shapeUpPairFormula.substBound ![tnM, tA, tPB, te₀, tg, tx, tz]

private lemma rshapeUpPair {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (tnM tA tPB te₀ tg tx tz : TermS (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (shapeUpPairF tnM tA tPB te₀ tg tx tz).Realize Empty.elim xs ↔
      ShapeUpPairM (tnM.realize (Sum.elim Empty.elim xs))
        (tA.realize (Sum.elim Empty.elim xs)) (tPB.realize (Sum.elim Empty.elim xs))
        (te₀.realize (Sum.elim Empty.elim xs)) (tg.realize (Sum.elim Empty.elim xs))
        (tx.realize (Sum.elim Empty.elim xs)) (tz.realize (Sum.elim Empty.elim xs)) := by
  rw [shapeUpPairF, rsubst, comp_vecCons, comp_vecCons, comp_vecCons, comp_vecCons,
    comp_vecCons, comp_vecCons, comp_vecCons, comp_vecEmpty]
  simp only [shapeUpPairFormula, realize_bdExMem, BoundedFormula.realize_inf, rhp, rspotSwapPair,
    fin_snoc_empty, fin_snoc_cons, rbvar, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, ← relMem_iff, ShapeUpPairM]

private def cardSwapPairFormula : BF 6 :=
  ∃' ∃' ∃' ∃' (kp (&6) (&7) (&4) ⊓ kp (&8) (&9) (&5) ⊓
    (((&6 =' &2) ⊓ ∃' ∃' (appAt (&3) (&2) (&7) (&10) (&11) ⊓
      (((&10 =' &2) ⊓ (&8 =' &6) ⊓ (&9 =' &7)) ⊔
       (∼(&10 =' &2) ⊓ hasSpadeAtF (&0) (&2) (&3) (&2) (&11) ⊓ (&8 =' &10) ⊓
         appAt (&3) (&2) (&9) (&2) (&11)) ⊔
       (∼(&10 =' &2) ⊓ ∼(hasSpadeAtF (&0) (&2) (&3) (&2) (&11)) ⊓
         (&8 =' &6) ⊓ (&9 =' &7))))) ⊔
     (∼(&6 =' &2) ⊓
      ((bdExMem (&1) (bdExMem (&0) (appAt (&3) (&2) (&7) (&2) (&10) ⊓
          appAt (&3) (&2) (&11) (&6) (&10) ⊓ (&8 =' &2) ⊓ (&9 =' &11)))) ⊔
       (∼(bdExMem (&1) (bdExMem (&0) (appAt (&3) (&2) (&7) (&2) (&10) ⊓
          appAt (&3) (&2) (&11) (&6) (&10)))) ⊓ (&8 =' &6) ⊓ (&9 =' &7))))))
private def cardSwapPairF {k : ℕ} (tA tB te₀ tg tx ty : TermS (Empty ⊕ Fin k)) : BF k :=
  cardSwapPairFormula.substBound ![tA, tB, te₀, tg, tx, ty]

private lemma rcardSwapPair {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (tA tB te₀ tg tx ty : TermS (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (cardSwapPairF tA tB te₀ tg tx ty).Realize Empty.elim xs ↔
      CardSwapPairM (tA.realize (Sum.elim Empty.elim xs))
        (tB.realize (Sum.elim Empty.elim xs)) (te₀.realize (Sum.elim Empty.elim xs))
        (tg.realize (Sum.elim Empty.elim xs)) (tx.realize (Sum.elim Empty.elim xs))
        (ty.realize (Sum.elim Empty.elim xs)) := by
  rw [cardSwapPairF, rsubst, comp_vecCons, comp_vecCons, comp_vecCons, comp_vecCons,
    comp_vecCons, comp_vecCons, comp_vecEmpty]
  simp only [cardSwapPairFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_sup, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
    realize_bdExMem, rkp, rappAt, rhasSpadeAt, fin_snoc_empty, fin_snoc_cons, rbvar,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← relMem_iff, CardSwapPairM,
    ne_eq, or_assoc, and_assoc]

private def shipOutPairFormula : BF 7 :=
  bdExMem (&2) (cardSwapPairF (&0) (&1) (&3) (&4) (&5) (&7) ⊓ hp (&4) (&7) (&6))
private def shipOutPairF {k : ℕ} (tA tB tPA te₀ tg tx tz : TermS (Empty ⊕ Fin k)) : BF k :=
  shipOutPairFormula.substBound ![tA, tB, tPA, te₀, tg, tx, tz]

private lemma rshipOutPair {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (tA tB tPA te₀ tg tx tz : TermS (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (shipOutPairF tA tB tPA te₀ tg tx tz).Realize Empty.elim xs ↔
      ShipOutPairM (tA.realize (Sum.elim Empty.elim xs))
        (tB.realize (Sum.elim Empty.elim xs)) (tPA.realize (Sum.elim Empty.elim xs))
        (te₀.realize (Sum.elim Empty.elim xs)) (tg.realize (Sum.elim Empty.elim xs))
        (tx.realize (Sum.elim Empty.elim xs)) (tz.realize (Sum.elim Empty.elim xs)) := by
  rw [shipOutPairF, rsubst, comp_vecCons, comp_vecCons, comp_vecCons, comp_vecCons,
    comp_vecCons, comp_vecCons, comp_vecCons, comp_vecEmpty]
  simp only [shipOutPairFormula, realize_bdExMem, BoundedFormula.realize_inf, rcardSwapPair, rhp,
    fin_snoc_empty, fin_snoc_cons, rbvar, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, ← relMem_iff, ShipOutPairM]

private def shapeUpRelFormula : BF 7 :=
  bdAllMem (&2) (bdAllMem (&3)
    (hp (&6) (&7) (&8) ⇔ shapeUpPairF (&0) (&1) (&3) (&4) (&5) (&7) (&8)))
private def shapeUpRelF {k : ℕ} (tnM tA tPA tPB te₀ tg th : TermS (Empty ⊕ Fin k)) : BF k :=
  shapeUpRelFormula.substBound ![tnM, tA, tPA, tPB, te₀, tg, th]

private lemma rshapeUpRel {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (tnM tA tPA tPB te₀ tg th : TermS (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (shapeUpRelF tnM tA tPA tPB te₀ tg th).Realize Empty.elim xs ↔
      ShapeUpRelM (tnM.realize (Sum.elim Empty.elim xs))
        (tA.realize (Sum.elim Empty.elim xs)) (tPA.realize (Sum.elim Empty.elim xs))
        (tPB.realize (Sum.elim Empty.elim xs)) (te₀.realize (Sum.elim Empty.elim xs))
        (tg.realize (Sum.elim Empty.elim xs)) (th.realize (Sum.elim Empty.elim xs)) := by
  rw [shapeUpRelF, rsubst, comp_vecCons, comp_vecCons, comp_vecCons, comp_vecCons,
    comp_vecCons, comp_vecCons, comp_vecCons, comp_vecEmpty]
  simp only [shapeUpRelFormula, realize_bdAllMem, BoundedFormula.realize_iff, rhp, rshapeUpPair,
    fin_snoc_empty, fin_snoc_cons, rbvar, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, ← relMem_iff, ShapeUpRelM]

private def shipOutRelFormula : BF 7 :=
  bdAllMem (&2) (bdAllMem (&3)
    (hp (&6) (&7) (&8) ⇔ shipOutPairF (&0) (&1) (&2) (&4) (&5) (&7) (&8)))
private def shipOutRelF {k : ℕ} (tA tB tPA tPB te₀ tg tg' : TermS (Empty ⊕ Fin k)) : BF k :=
  shipOutRelFormula.substBound ![tA, tB, tPA, tPB, te₀, tg, tg']

private lemma rshipOutRel {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (tA tB tPA tPB te₀ tg tg' : TermS (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (shipOutRelF tA tB tPA tPB te₀ tg tg').Realize Empty.elim xs ↔
      ShipOutRelM (tA.realize (Sum.elim Empty.elim xs))
        (tB.realize (Sum.elim Empty.elim xs)) (tPA.realize (Sum.elim Empty.elim xs))
        (tPB.realize (Sum.elim Empty.elim xs)) (te₀.realize (Sum.elim Empty.elim xs))
        (tg.realize (Sum.elim Empty.elim xs)) (tg'.realize (Sum.elim Empty.elim xs)) := by
  rw [shipOutRelF, rsubst, comp_vecCons, comp_vecCons, comp_vecCons, comp_vecCons,
    comp_vecCons, comp_vecCons, comp_vecCons, comp_vecEmpty]
  simp only [shipOutRelFormula, realize_bdAllMem, BoundedFormula.realize_iff, rhp, rshipOutPair,
    fin_snoc_empty, fin_snoc_cons, rbvar, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, ← relMem_iff, ShipOutRelM]

private def hasSeqAtFormula : BF 6 :=
  ∃' (hp (&0) (&1) (&6) ⊓ appAt (&6) (&2) (&3) (&4) (&5))
private def hasSeqAtF {k : ℕ} (tF tk ti ta tj tb : TermS (Empty ⊕ Fin k)) : BF k :=
  hasSeqAtFormula.substBound ![tF, tk, ti, ta, tj, tb]

private lemma rhasSeqAt {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (tF tk ti ta tj tb : TermS (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (hasSeqAtF tF tk ti ta tj tb).Realize Empty.elim xs ↔
      HasSeqAtM (tF.realize (Sum.elim Empty.elim xs)) (tk.realize (Sum.elim Empty.elim xs))
        (ti.realize (Sum.elim Empty.elim xs)) (ta.realize (Sum.elim Empty.elim xs))
        (tj.realize (Sum.elim Empty.elim xs)) (tb.realize (Sum.elim Empty.elim xs)) := by
  rw [hasSeqAtF, rsubst, comp_vecCons, comp_vecCons, comp_vecCons, comp_vecCons, comp_vecCons,
    comp_vecCons, comp_vecEmpty]
  simp only [hasSeqAtFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf, rhp, rappAt,
    fin_snoc_empty, fin_snoc_cons, rbvar, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, HasSeqAtM]

end ShortSeqFormulas

/-! ### 3. Properties of `shortShapeUp`, `shortShipOut`, and Step Construction -/

section ShortSeqLemmas
variable {M : Type*} [Language.setTheory.Structure M] [hM : M ⊨ zfTheory]

omit hM in
private lemma injM_func {A B f : M} (h : InjM A B f) : FuncOnM A B f :=
  ((injM_iff A B f).mp h).1

omit hM in
private lemma injM_inj {A B f : M} (h : InjM A B f) :
    ∀ a₁ a₂ b : M, RelMem a₁ A → RelMem a₂ A → RelMem b B →
      HasPairM f a₁ b → HasPairM f a₂ b → a₁ = a₂ :=
  fun a₁ a₂ b ha₁ ha₂ hb ↦ ((injM_iff A B f).mp h).2 a₁ ha₁ a₂ ha₂ b hb

private lemma appAt_mem {nM A B PA PB g i a j b : M} (hPA : ProdM nM A PA)
    (hPB : ProdM nM B PB) (hg : FuncOnM PA PB g) (happ : AppAtM g i a j b) :
    RelMem i nM ∧ RelMem a A ∧ RelMem j nM ∧ RelMem b B := by
  obtain ⟨p, q, hp, hq, hgpq⟩ := happ
  obtain ⟨p', hpP, hgp⟩ := (hasPairM_iff g p q).mp hgpq
  obtain ⟨p'', hp''PA, q', hq'PB, hpq'⟩ := ((funcOnM_iff PA PB g).mp hg).1 p' hpP
  obtain ⟨rfl, rfl⟩ := zf_pair_inj hgp hpq'
  obtain ⟨i', hi', a', ha', hpi'⟩ := ((prodM_iff nM A PA).mp hPA).2 p hp''PA
  obtain ⟨rfl, rfl⟩ := zf_pair_inj hp hpi'
  obtain ⟨j', hj', b', hb', hqj'⟩ := ((prodM_iff nM B PB).mp hPB).2 q hq'PB
  obtain ⟨rfl, rfl⟩ := zf_pair_inj hq hqj'
  exact ⟨hi', ha', hj', hb'⟩

private lemma appAt_exists {nM A B PA PB g i a : M} (hPA : ProdM nM A PA)
    (hPB : ProdM nM B PB) (hg : FuncOnM PA PB g) (hi : RelMem i nM) (ha : RelMem a A) :
    ∃ j b : M, RelMem j nM ∧ RelMem b B ∧ AppAtM g i a j b := by
  obtain ⟨p, hp⟩ := zf_pair i a
  have hpPA := relMem_of_hasPair (((prodM_iff nM A PA).mp hPA).1 i hi a ha) hp
  obtain ⟨q, hqPB, hgpq⟩ := ((funcOnM_iff PA PB g).mp hg).2.1 p hpPA
  obtain ⟨j, hj, b, hb, hq⟩ := ((prodM_iff nM B PB).mp hPB).2 q hqPB
  exact ⟨j, b, hj, hb, p, q, hp, hq, hgpq⟩

private lemma appAt_func {nM A B PA PB g i a j₁ b₁ j₂ b₂ : M} (hPA : ProdM nM A PA)
    (hPB : ProdM nM B PB) (hg : FuncOnM PA PB g)
    (h1 : AppAtM g i a j₁ b₁) (h2 : AppAtM g i a j₂ b₂) : j₁ = j₂ ∧ b₁ = b₂ := by
  have hm₁ := appAt_mem hPA hPB hg h1; have hm₂ := appAt_mem hPA hPB hg h2
  obtain ⟨p₁, q₁, hp₁, hq₁, hg₁⟩ := h1; obtain ⟨p₂, q₂, hp₂, hq₂, hg₂⟩ := h2
  obtain rfl : p₁ = p₂ := zf_pair_uniq hp₁ hp₂
  have hpPA := relMem_of_hasPair (((prodM_iff nM A PA).mp hPA).1 i hm₁.1 a hm₁.2.1) hp₁
  have hq₁PB := relMem_of_hasPair (((prodM_iff nM B PB).mp hPB).1 j₁ hm₁.2.2.1 b₁ hm₁.2.2.2) hq₁
  have hq₂PB := relMem_of_hasPair (((prodM_iff nM B PB).mp hPB).1 j₂ hm₂.2.2.1 b₂ hm₂.2.2.2) hq₂
  have hqEq := ((funcOnM_iff PA PB g).mp hg).2.2 p₁ hpPA q₁ hq₁PB q₂ hq₂PB hg₁ hg₂
  exact zf_pair_inj hq₁ (hqEq ▸ hq₂)

private lemma appAt_inj {nM A B PA PB g i₁ a₁ i₂ a₂ j b : M} (hPA : ProdM nM A PA)
    (hPB : ProdM nM B PB) (hg : InjM PA PB g)
    (h1 : AppAtM g i₁ a₁ j b) (h2 : AppAtM g i₂ a₂ j b) : i₁ = i₂ ∧ a₁ = a₂ := by
  have hm₁ := appAt_mem hPA hPB (injM_func hg) h1
  have hm₂ := appAt_mem hPA hPB (injM_func hg) h2
  obtain ⟨p₁, q₁, hp₁, hq₁, hg₁⟩ := h1; obtain ⟨p₂, q₂, hp₂, hq₂, hg₂⟩ := h2
  obtain rfl : q₁ = q₂ := zf_pair_uniq hq₁ hq₂
  have hp₁PA := relMem_of_hasPair (((prodM_iff nM A PA).mp hPA).1 i₁ hm₁.1 a₁ hm₁.2.1) hp₁
  have hp₂PA := relMem_of_hasPair (((prodM_iff nM A PA).mp hPA).1 i₂ hm₂.1 a₂ hm₂.2.1) hp₂
  have hqPB := relMem_of_hasPair (((prodM_iff nM B PB).mp hPB).1 j hm₁.2.2.1 b hm₁.2.2.2) hq₁
  have hpEq := injM_inj hg p₁ p₂ q₁ hp₁PA hp₂PA hqPB hg₁ hg₂
  exact zf_pair_inj hp₁ (hpEq ▸ hp₂)

private lemma leftmostSpade_uniq {nM A e₀ g b j₁ j₂ : M} (hn : IsFiniteOrdinalM nM)
    (h1 : IsLeftmostSpadeM nM A e₀ g b j₁) (h2 : IsLeftmostSpadeM nM A e₀ g b j₂) :
    j₁ = j₂ := by
  rcases zf_omega_trichotomy (isFiniteOrdinal_mem hn h1.1) (isFiniteOrdinal_mem hn h2.1) with
    h12 | rfl | h21
  · exact (h2.2.2 j₁ h12 h1.2.1).elim
  · rfl
  · exact (h1.2.2 j₂ h21 h2.2.1).elim

private lemma leftmostSpade_exists {nM A e₀ g b : M} (hn : IsFiniteOrdinalM nM)
    (hex : ∃ j : M, RelMem j nM ∧ HasSpadeAtM A e₀ g j b) :
    ∃ j₀ : M, IsLeftmostSpadeM nM A e₀ g b j₀ := by
  obtain ⟨j₁, hj₁n, hj₁⟩ := hex
  let φ : BF 5 := hasSpadeAtF (&0) (&1) (&2) (&4) (&3)
  obtain ⟨S, _, hS⟩ := zf_subset_of_formula φ ![A, e₀, g, b] nM
  have hS_iff (j : M) : RelMem j S ↔ RelMem j nM ∧ HasSpadeAtM A e₀ g j b := by
    rw [hS j]; simp only [φ, rhasSpadeAt, fin_snoc_empty, fin_snoc_cons, rbvar,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  obtain ⟨j₀, hj₀S, hmin⟩ := zf_foundation ⟨j₁, (hS_iff j₁).mpr ⟨hj₁n, hj₁⟩⟩
  obtain ⟨hj₀n, hj₀sp⟩ := (hS_iff j₀).mp hj₀S
  exact ⟨j₀, hj₀n, hj₀sp, fun j hj hsp ↦
    hmin j hj ((hS_iff j).mpr ⟨zf_omega_trans hn hj₀n hj, hsp⟩)⟩

omit hM in
private lemma spotSwap_symm {nM A e₀ g x y : M}
    (h : SpotSwapPairM nM A e₀ g x y) : SpotSwapPairM nM A e₀ g y x := by
  obtain ⟨i, b, i', hpx, hpy, hor⟩ := h
  refine ⟨i', b, i, hpy, hpx, ?_⟩
  rcases hor with ⟨hn0, j₀, hj₀, hcas⟩ | ⟨hcond, rfl⟩
  · refine .inl ⟨hn0, j₀, hj₀, ?_⟩
    rcases hcas with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hne1, hne2, rfl⟩
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (.inr ⟨hne1, hne2, rfl⟩)
  · exact .inr ⟨hcond, rfl⟩

private lemma spotSwap_unique_at {nM A B PB e₀ g : M} (hn : IsFiniteOrdinalM nM)
    (he₀ : RelMem e₀ nM) (hPB : ProdM nM B PB) {x : M} (hx : RelMem x PB) :
    ∃! y : M, RelMem y PB ∧ SpotSwapPairM nM A e₀ g x y := by
  have hPB' := (prodM_iff nM B PB).mp hPB
  obtain ⟨i, hi, b, hb, hpx⟩ := hPB'.2 x hx
  have huniq : ∀ y₁ y₂ : M, SpotSwapPairM nM A e₀ g x y₁ → SpotSwapPairM nM A e₀ g x y₂ →
      y₁ = y₂ := by
    intro y₁ y₂ h1 h2
    obtain ⟨i₁, b₁, i₁', hpx₁, hpy₁, hor₁⟩ := h1
    obtain ⟨i₂, b₂, i₂', hpx₂, hpy₂, hor₂⟩ := h2
    obtain ⟨hi₁, hb₁⟩ := zf_pair_inj hpx hpx₁; obtain ⟨hi₂, hb₂⟩ := zf_pair_inj hpx hpx₂
    rw [← hi₁] at hor₁; rw [← hb₁] at hpy₁ hor₁
    rw [← hi₂] at hor₂; rw [← hb₂] at hpy₂ hor₂
    rcases hor₁ with ⟨hn0₁, j₀₁, hj₀₁, hc₁⟩ | ⟨hc₁, hi₁'⟩ <;>
      rcases hor₂ with ⟨hn0₂, j₀₂, hj₀₂, hc₂⟩ | ⟨hc₂, hi₂'⟩
    · obtain rfl : j₀₁ = j₀₂ := leftmostSpade_uniq hn hj₀₁ hj₀₂
      have hjne : j₀₁ ≠ e₀ := fun hEq ↦ hn0₁ (hEq ▸ hj₀₁.2.1)
      have hiEq : i₁' = i₂' := by
        rcases hc₁ with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b, h1c⟩ <;>
          rcases hc₂ with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b, h2c⟩
        · exact h1b.trans h2b.symm
        · exact (hjne (h2a.symm.trans h1a)).elim
        · exact (h2a h1a).elim
        · exact (hjne (h1a.symm.trans h2a)).elim
        · exact h1b.trans h2b.symm
        · exact (h2b h1a).elim
        · exact (h1a h2a).elim
        · exact (h1b h2a).elim
        · exact h1c.trans h2c.symm
      exact zf_pair_uniq hpy₁ (hiEq ▸ hpy₂)
    · rcases hc₂ with h0 | hno
      · exact (hn0₁ h0).elim
      · exact (hno ⟨j₀₁, hj₀₁.1, hj₀₁.2.1⟩).elim
    · rcases hc₁ with h0 | hno
      · exact (hn0₂ h0).elim
      · exact (hno ⟨j₀₂, hj₀₂.1, hj₀₂.2.1⟩).elim
    · exact zf_pair_uniq hpy₁ ((hi₁'.trans hi₂'.symm) ▸ hpy₂)
  by_cases hcond : ¬ HasSpadeAtM A e₀ g e₀ b ∧ ∃ j : M, RelMem j nM ∧ HasSpadeAtM A e₀ g j b
  · obtain ⟨j₀, hj₀⟩ := leftmostSpade_exists hn hcond.2
    by_cases hie : i = e₀
    · obtain ⟨y, hy⟩ := zf_pair j₀ b
      exact ⟨y, ⟨relMem_of_hasPair (hPB'.1 j₀ hj₀.1 b hb) hy,
        ⟨i, b, j₀, hpx, hy, .inl ⟨hcond.1, j₀, hj₀, .inl ⟨hie, rfl⟩⟩⟩⟩,
        fun y' ⟨_, hy'⟩ ↦ huniq y' y hy'
          ⟨i, b, j₀, hpx, hy, .inl ⟨hcond.1, j₀, hj₀, .inl ⟨hie, rfl⟩⟩⟩⟩
    · by_cases hij : i = j₀
      · obtain ⟨y, hy⟩ := zf_pair e₀ b
        exact ⟨y, ⟨relMem_of_hasPair (hPB'.1 e₀ he₀ b hb) hy,
          ⟨i, b, e₀, hpx, hy, .inl ⟨hcond.1, j₀, hj₀, .inr (.inl ⟨hij, rfl⟩)⟩⟩⟩,
          fun y' ⟨_, hy'⟩ ↦ huniq y' y hy'
            ⟨i, b, e₀, hpx, hy, .inl ⟨hcond.1, j₀, hj₀, .inr (.inl ⟨hij, rfl⟩)⟩⟩⟩
      · exact ⟨x, ⟨hx, ⟨i, b, i, hpx, hpx, .inl ⟨hcond.1, j₀, hj₀, .inr (.inr ⟨hie, hij, rfl⟩)⟩⟩⟩,
          fun y' ⟨_, hy'⟩ ↦ huniq y' x hy'
            ⟨i, b, i, hpx, hpx, .inl ⟨hcond.1, j₀, hj₀, .inr (.inr ⟨hie, hij, rfl⟩)⟩⟩⟩
  · have hor : HasSpadeAtM A e₀ g e₀ b ∨ ¬ ∃ j : M, RelMem j nM ∧ HasSpadeAtM A e₀ g j b := by
      by_cases h0 : HasSpadeAtM A e₀ g e₀ b
      · exact .inl h0
      · exact .inr fun hex ↦ hcond ⟨h0, hex⟩
    exact ⟨x, ⟨hx, ⟨i, b, i, hpx, hpx, .inr ⟨hor, rfl⟩⟩⟩,
      fun y' ⟨_, hy'⟩ ↦ huniq y' x hy' ⟨i, b, i, hpx, hpx, .inr ⟨hor, rfl⟩⟩⟩

private lemma exists_shapeUp {nM A B PA PB e₀ g : M} (hn : IsFiniteOrdinalM nM)
    (he₀ : RelMem e₀ nM) (hPB : ProdM nM B PB) (hg : InjM PA PB g) :
    ∃ h : M, InjM PA PB h ∧ ShapeUpRelM nM A PA PB e₀ g h := by
  have hgF := (funcOnM_iff PA PB g).mp (injM_func hg)
  let φ : BF 7 := shapeUpPairF (&0) (&1) (&2) (&3) (&4) (&5) (&6)
  have hφ (x z : M) : φ.Realize Empty.elim (Fin.snoc (Fin.snoc ![nM, A, PB, e₀, g] x) z) ↔
      ShapeUpPairM nM A PB e₀ g x z := by
    simp only [φ, rshapeUpPair, fin_snoc_empty, fin_snoc_cons, rbvar, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
  obtain ⟨h, hh, hhas⟩ := zf_func_of_unique φ ![nM, A, PB, e₀, g] PA PB fun x hx ↦ by
    obtain ⟨y, hy, hgy⟩ := hgF.2.1 x hx
    obtain ⟨z, ⟨hz, hsw⟩, hzu⟩ := spotSwap_unique_at (A := A) (g := g) hn he₀ hPB hy
    refine ⟨z, ⟨hz, (hφ x z).mpr ⟨y, hy, hgy, hsw⟩⟩, fun z' ⟨hz', hφz'⟩ ↦ ?_⟩
    obtain ⟨y', hy', hgy', hsw'⟩ := (hφ x z').mp hφz'
    have hy_eq : y' = y := hgF.2.2 x hx y' hy' y hy hgy' hgy
    exact hzu z' ⟨hz', hy_eq ▸ hsw'⟩
  have hrel : ShapeUpRelM nM A PA PB e₀ g h := fun x hx z hz ↦
    (hhas x z hx hz).trans (hφ x z)
  refine ⟨h, (injM_iff PA PB h).mpr ⟨hh, fun x₁ hx₁ x₂ hx₂ z hz h1 h2 ↦ ?_⟩, hrel⟩
  obtain ⟨y₁, hy₁, hg₁, hsw₁⟩ := (hrel x₁ hx₁ z hz).mp h1
  obtain ⟨y₂, hy₂, hg₂, hsw₂⟩ := (hrel x₂ hx₂ z hz).mp h2
  obtain ⟨_, _, hyu⟩ := spotSwap_unique_at (A := A) (g := g) hn he₀ hPB hz
  have hyEq := (hyu y₁ ⟨hy₁, spotSwap_symm hsw₁⟩).trans (hyu y₂ ⟨hy₂, spotSwap_symm hsw₂⟩).symm
  exact injM_inj hg x₁ x₂ y₁ hx₁ hx₂ hy₁ hg₁ (hyEq ▸ hg₂)

private lemma shapeUp_inv {nM A B PA PB e₀ g h i b : M} (hn : IsFiniteOrdinalM nM)
    (he₀ : RelMem e₀ nM) (hPA : ProdM nM A PA) (hPB : ProdM nM B PB)
    (hrel : ShapeUpRelM nM A PA PB e₀ g h) (hi : RelMem i nM) (hb : RelMem b B)
    (hsp : HasSpadeAtM A e₀ h i b) : HasSpadeAtM A e₀ h e₀ b := by
  obtain ⟨a, ha, p, q, hp, hq, hhpq⟩ := hsp
  have hpPA := relMem_of_hasPair (((prodM_iff nM A PA).mp hPA).1 e₀ he₀ a ha) hp
  have hqPB := relMem_of_hasPair (((prodM_iff nM B PB).mp hPB).1 i hi b hb) hq
  obtain ⟨y, hyPB, hgpy, i₁, b₁, _, hpy, hqi'', _⟩ := (hrel p hpPA q hqPB).mp hhpq
  have hb₁ : b = b₁ := (zf_pair_inj hq hqi'').2
  obtain ⟨i', hi', _, _, hpy'⟩ := ((prodM_iff nM B PB).mp hPB).2 y hyPB
  have hi₁ : RelMem i₁ nM := (zf_pair_inj hpy hpy').1 ▸ hi'
  rw [← hb₁] at hpy
  by_cases h0 : HasSpadeAtM A e₀ g e₀ b
  · have ⟨a₀, ha₀, p₀, q₀, hp₀, hq₀, hgp₀⟩ := h0
    have hp₀PA := relMem_of_hasPair (((prodM_iff nM A PA).mp hPA).1 e₀ he₀ a₀ ha₀) hp₀
    have hq₀PB := relMem_of_hasPair (((prodM_iff nM B PB).mp hPB).1 e₀ he₀ b hb) hq₀
    refine ⟨a₀, ha₀, p₀, q₀, hp₀, hq₀, (hrel p₀ hp₀PA q₀ hq₀PB).mpr
      ⟨q₀, hq₀PB, hgp₀, e₀, b, e₀, hq₀, hq₀, .inr ⟨.inl h0, rfl⟩⟩⟩
  · have hex : ∃ j : M, RelMem j nM ∧ HasSpadeAtM A e₀ g j b :=
      ⟨i₁, hi₁, a, ha, p, y, hp, hpy, hgpy⟩
    obtain ⟨j₀, hj₀⟩ := leftmostSpade_exists hn hex
    obtain ⟨a₀, ha₀, p₀, q₀, hp₀, hq₀, hgp₀⟩ := hj₀.2.1
    have hp₀PA := relMem_of_hasPair (((prodM_iff nM A PA).mp hPA).1 e₀ he₀ a₀ ha₀) hp₀
    obtain ⟨qe, hqe⟩ := zf_pair e₀ b
    have hqePB := relMem_of_hasPair (((prodM_iff nM B PB).mp hPB).1 e₀ he₀ b hb) hqe
    refine ⟨a₀, ha₀, p₀, qe, hp₀, hqe, (hrel p₀ hp₀PA qe hqePB).mpr
      ⟨q₀, relMem_of_hasPair (((prodM_iff nM B PB).mp hPB).1 j₀ hj₀.1 b hb) hq₀, hgp₀,
       j₀, b, e₀, hq₀, hqe, .inl ⟨h0, j₀, hj₀, .inr (.inl ⟨rfl, rfl⟩)⟩⟩⟩

private lemma cardSwap_symm {nM A B PA PB e₀ g x y : M} (hPA : ProdM nM A PA)
    (hPB : ProdM nM B PB) (hg : FuncOnM PA PB g) (hx : RelMem x PA)
    (h : CardSwapPairM A B e₀ g x y) : CardSwapPairM A B e₀ g y x := by
  obtain ⟨s, a, s', a', hpx, hpy, hor⟩ := h
  obtain ⟨_, _, a₁, ha₁, hpx₁⟩ := ((prodM_iff nM A PA).mp hPA).2 x hx
  rw [← (zf_pair_inj hpx hpx₁).2] at ha₁
  refine ⟨s', a', s, a, hpy, hpx, ?_⟩
  rcases hor with ⟨hse, i, b, happ, hcas⟩ | ⟨hne, hcas⟩
  · rcases hcas with ⟨hie, hs', ha'⟩ | ⟨hine, _, hs', happ'⟩ | ⟨hine, hn0, hs', ha'⟩
    · refine .inl ⟨hs'.trans hse, e₀, b, ha' ▸ hie ▸ happ, .inl ⟨rfl, hs'.symm, ha'.symm⟩⟩
    · have ⟨_, _, _, hb⟩ := appAt_mem hPA hPB hg happ
      exact .inr ⟨hs'.symm ▸ hine, .inl ⟨b, hb, a, ha₁, happ', hs' ▸ happ, hse, rfl⟩⟩
    · refine .inl ⟨hs'.trans hse, i, b, ha' ▸ happ, .inr (.inr ⟨hine, hn0, hs'.symm, ha'.symm⟩)⟩
  · rcases hcas with ⟨b, _, a₀, _, happ0, happS, hs', ha'⟩ | ⟨hno, hs', ha'⟩
    · exact .inl ⟨hs', s, b, ha' ▸ happS, .inr (.inl ⟨hne, ⟨a, ha₁, happ0⟩, rfl, happ0⟩)⟩
    · exact .inr ⟨hs'.symm ▸ hne, .inr ⟨hs' ▸ ha' ▸ hno, hs'.symm, ha'.symm⟩⟩

private lemma cardSwap_unique_at {nM A B PA PB e₀ g : M} (he₀ : RelMem e₀ nM)
    (hPA : ProdM nM A PA) (hPB : ProdM nM B PB) (hg : InjM PA PB g)
    {x : M} (hx : RelMem x PA) :
    ∃! y : M, RelMem y PA ∧ CardSwapPairM A B e₀ g x y := by
  have hPA' := (prodM_iff nM A PA).mp hPA
  obtain ⟨s, hs, a, ha, hpx⟩ := hPA'.2 x hx
  have huniq : ∀ y₁ y₂ : M, CardSwapPairM A B e₀ g x y₁ → CardSwapPairM A B e₀ g x y₂ →
      y₁ = y₂ := by
    intro y₁ y₂ h1 h2
    obtain ⟨s₁, a₁, s₁', a₁', hpx₁, hpy₁, hor₁⟩ := h1
    obtain ⟨s₂, a₂, s₂', a₂', hpx₂, hpy₂, hor₂⟩ := h2
    obtain ⟨hs₁, ha₁⟩ := zf_pair_inj hpx hpx₁; obtain ⟨hs₂, ha₂⟩ := zf_pair_inj hpx hpx₂
    rw [← hs₁, ← ha₁] at hor₁; rw [← hs₂, ← ha₂] at hor₂
    have hsEq : s₁' = s₂' ∧ a₁' = a₂' := by
      rcases hor₁ with ⟨h1e, i₁, b₁, happ₁, hc₁⟩ | ⟨hne₁, hc₁⟩ <;>
        rcases hor₂ with ⟨h2e, i₂, b₂, happ₂, hc₂⟩ | ⟨hne₂, hc₂⟩
      · obtain ⟨hi_eq, hb_eq⟩ := appAt_func hPA hPB (injM_func hg) happ₁ happ₂
        rw [← hi_eq, ← hb_eq] at hc₂
        rcases hc₁ with ⟨h1i, h1s, h1a⟩ | ⟨hine₁, hsp₁, h1s, ha₁'⟩ | ⟨hine₁, hn₁, h1s, h1a⟩ <;>
          rcases hc₂ with ⟨h2i, h2s, h2a⟩ | ⟨hine₂, hsp₂, h2s, ha₂'⟩ | ⟨hine₂, hn₂, h2s, h2a⟩
        · exact ⟨h1s.trans h2s.symm, h1a.trans h2a.symm⟩
        · exact (hine₂ h1i).elim
        · exact (hine₂ h1i).elim
        · exact (hine₁ h2i).elim
        · exact ⟨h1s.trans h2s.symm, (appAt_inj hPA hPB hg ha₁' ha₂').2⟩
        · exact (hn₂ hsp₁).elim
        · exact (hine₁ h2i).elim
        · exact (hn₁ hsp₂).elim
        · exact ⟨h1s.trans h2s.symm, h1a.trans h2a.symm⟩
      · exact (hne₂ h1e).elim
      · exact (hne₁ h2e).elim
      · rcases hc₁ with ⟨b₁, _, a₀₁, _, h0₁, hS₁, h1s, h1a⟩ | ⟨hn₁, h1s, h1a⟩ <;>
          rcases hc₂ with ⟨b₂, hb₂, a₀₂, ha₀₂, h0₂, hS₂, h2s, h2a⟩ | ⟨hn₂, h2s, h2a⟩
        · have hb_eq : b₁ = b₂ := (appAt_func hPA hPB (injM_func hg) h0₁ h0₂).2
          have ha₀_eq := (appAt_inj hPA hPB hg hS₁ (hb_eq ▸ hS₂)).2
          exact ⟨h1s.trans h2s.symm, h1a.trans (ha₀_eq.trans h2a.symm)⟩
        · exact (hn₂ ⟨b₁, (appAt_mem hPA hPB (injM_func hg) h0₁).2.2.2, a₀₁,
            (appAt_mem hPA hPB (injM_func hg) hS₁).2.1, h0₁, hS₁⟩).elim
        · exact (hn₁ ⟨b₂, hb₂, a₀₂, ha₀₂, h0₂, hS₂⟩).elim
        · exact ⟨h1s.trans h2s.symm, h1a.trans h2a.symm⟩
    exact zf_pair_uniq hpy₁ (hsEq.1 ▸ hsEq.2 ▸ hpy₂)
  by_cases hse : s = e₀
  · have hpxe : PairM e₀ a x := hse ▸ hpx
    obtain ⟨i, b, hi, _, happ⟩ := appAt_exists hPA hPB (injM_func hg) he₀ ha
    by_cases hie : i = e₀
    · exact ⟨x, ⟨hx, ⟨s, a, s, a, hpx, hpx, .inl ⟨hse, i, b, happ, .inl ⟨hie, rfl, rfl⟩⟩⟩⟩,
        fun y' ⟨_, hy'⟩ ↦ huniq y' x hy'
          ⟨s, a, s, a, hpx, hpx, .inl ⟨hse, i, b, happ, .inl ⟨hie, rfl, rfl⟩⟩⟩⟩
    · by_cases hsp : HasSpadeAtM A e₀ g e₀ b
      · obtain ⟨a₀, ha₀, happ₀⟩ := hsp
        obtain ⟨y, hy⟩ := zf_pair i a₀
        refine ⟨y, ⟨relMem_of_hasPair (hPA'.1 i hi a₀ ha₀) hy,
          ⟨s, a, i, a₀, hpx, hy, .inl ⟨hse, i, b, happ, .inr (.inl ⟨hie, ⟨a₀, ha₀, happ₀⟩,
            rfl, happ₀⟩)⟩⟩⟩, fun y' ⟨_, hy'⟩ ↦ huniq y' y hy'
            ⟨s, a, i, a₀, hpx, hy, .inl ⟨hse, i, b, happ, .inr (.inl ⟨hie, ⟨a₀, ha₀, happ₀⟩,
              rfl, happ₀⟩)⟩⟩⟩
      · exact ⟨x, ⟨hx, ⟨s, a, s, a, hpx, hpx,
          .inl ⟨hse, i, b, happ, .inr (.inr ⟨hie, hsp, rfl, rfl⟩)⟩⟩⟩,
          fun y' ⟨_, hy'⟩ ↦ huniq y' x hy'
            ⟨s, a, s, a, hpx, hpx, .inl ⟨hse, i, b, happ, .inr (.inr ⟨hie, hsp, rfl, rfl⟩)⟩⟩⟩
  · by_cases hex : ∃ b : M, RelMem b B ∧ ∃ a₀ : M, RelMem a₀ A ∧
        AppAtM g e₀ a e₀ b ∧ AppAtM g e₀ a₀ s b
    · obtain ⟨b, hb, a₀, ha₀, h0, hS⟩ := hex
      obtain ⟨y, hy⟩ := zf_pair e₀ a₀
      exact ⟨y, ⟨relMem_of_hasPair (hPA'.1 e₀ he₀ a₀ ha₀) hy,
        ⟨s, a, e₀, a₀, hpx, hy, .inr ⟨hse, .inl ⟨b, hb, a₀, ha₀, h0, hS, rfl, rfl⟩⟩⟩⟩,
        fun y' ⟨_, hy'⟩ ↦ huniq y' y hy'
          ⟨s, a, e₀, a₀, hpx, hy, .inr ⟨hse, .inl ⟨b, hb, a₀, ha₀, h0, hS, rfl, rfl⟩⟩⟩⟩
    · exact ⟨x, ⟨hx, ⟨s, a, s, a, hpx, hpx, .inr ⟨hse, .inr ⟨hex, rfl, rfl⟩⟩⟩⟩,
        fun y' ⟨_, hy'⟩ ↦ huniq y' x hy'
          ⟨s, a, s, a, hpx, hpx, .inr ⟨hse, .inr ⟨hex, rfl, rfl⟩⟩⟩⟩

private lemma exists_shipOut {nM A B PA PB e₀ g : M} (he₀ : RelMem e₀ nM)
    (hPA : ProdM nM A PA) (hPB : ProdM nM B PB) (hg : InjM PA PB g) :
    ∃ g' : M, InjM PA PB g' ∧ ShipOutRelM A B PA PB e₀ g g' := by
  have hgF := (funcOnM_iff PA PB g).mp (injM_func hg)
  let φ : BF 7 := shipOutPairF (&0) (&1) (&2) (&3) (&4) (&5) (&6)
  have hφ (x z : M) : φ.Realize Empty.elim (Fin.snoc (Fin.snoc ![A, B, PA, e₀, g] x) z) ↔
      ShipOutPairM A B PA e₀ g x z := by
    simp only [φ, rshipOutPair, fin_snoc_empty, fin_snoc_cons, rbvar, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
  obtain ⟨g', hg', hhas⟩ := zf_func_of_unique φ ![A, B, PA, e₀, g] PA PB fun x hx ↦ by
    obtain ⟨y, ⟨hy, hsw⟩, hyu⟩ := cardSwap_unique_at (B := B) he₀ hPA hPB hg hx
    obtain ⟨z, hz, hgyz⟩ := hgF.2.1 y hy
    refine ⟨z, ⟨hz, (hφ x z).mpr ⟨y, hy, hsw, hgyz⟩⟩, fun z' ⟨hz', hφz'⟩ ↦ ?_⟩
    obtain ⟨y', hy', hsw', hgy'z'⟩ := (hφ x z').mp hφz'
    have hy_eq : y' = y := hyu y' ⟨hy', hsw'⟩
    exact hgF.2.2 y hy z' hz' z hz (hy_eq ▸ hgy'z') hgyz
  have hrel : ShipOutRelM A B PA PB e₀ g g' := fun x hx z hz ↦
    (hhas x z hx hz).trans (hφ x z)
  refine ⟨g', (injM_iff PA PB g').mpr ⟨hg', fun x₁ hx₁ x₂ hx₂ z hz h1 h2 ↦ ?_⟩, hrel⟩
  obtain ⟨y₁, hy₁, hsw₁, hg₁⟩ := (hrel x₁ hx₁ z hz).mp h1
  obtain ⟨y₂, hy₂, hsw₂, hg₂⟩ := (hrel x₂ hx₂ z hz).mp h2
  have hy_eq : y₁ = y₂ := injM_inj hg y₁ y₂ z hy₁ hy₂ hz hg₁ hg₂
  obtain ⟨_, _, hxu⟩ := cardSwap_unique_at (B := B) he₀ hPA hPB hg hy₁
  exact (hxu x₁ ⟨hx₁, cardSwap_symm hPA hPB (injM_func hg) hx₁ hsw₁⟩).trans
    (hxu x₂ ⟨hx₂, cardSwap_symm hPA hPB (injM_func hg) hx₂ (hy_eq ▸ hsw₂)⟩).symm

private lemma funcOn_ext {A B f₁ f₂ : M} (h1 : FuncOnM A B f₁) (h2 : FuncOnM A B f₂)
    (heq : ∀ x z : M, RelMem x A → RelMem z B → (HasPairM f₁ x z ↔ HasPairM f₂ x z)) :
    f₁ = f₂ := by
  have h1' := (funcOnM_iff A B f₁).mp h1; have h2' := (funcOnM_iff A B f₂).mp h2
  refine zf_ext fun p ↦ ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · obtain ⟨x, hx, z, hz, hpxz⟩ := h1'.1 p hp
    exact relMem_of_hasPair ((heq x z hx hz).mp ((hasPairM_iff f₁ x z).mpr ⟨p, hp, hpxz⟩)) hpxz
  · obtain ⟨x, hx, z, hz, hpxz⟩ := h2'.1 p hp
    exact relMem_of_hasPair ((heq x z hx hz).mpr ((hasPairM_iff f₂ x z).mpr ⟨p, hp, hpxz⟩)) hpxz

end ShortSeqLemmas

/-! ### 4. Choice-Free Doyle--Qiu Short-Sequence Cancellation (`zf_shortSeq_cancel`) -/

section ShortSeqCancel
variable {M : Type*} [Language.setTheory.Structure M] [hM : M ⊨ zfTheory]

private lemma zf_shortSeq_cancel_aux {nM mM e₀ A B PA PB f ω : M}
    (hn : IsFiniteOrdinalM nM) (hm : IsFiniteOrdinalM mM) (hms : SuccM mM nM)
    (hmne : ¬ EmptyM mM) (he₀ : EmptyM e₀) (he₀n : RelMem e₀ nM)
    (hPA : ProdM nM A PA) (hPB : ProdM nM B PB) (hf : InjM PA PB f) (hω : OmegaM ω) :
    ∃ g : M, InjM A B g := by
  have hω' := (omegaM_iff ω).mp hω; have hms' := (succM_iff mM nM).mp hms
  obtain ⟨Q, hQ⟩ := zf_prod PA PB; have hQ' := (prodM_iff PA PB Q).mp hQ
  obtain ⟨𝒫Q, h𝒫Q⟩ := zf_powerset Q; rw [powersetM_iff] at h𝒫Q
  let φD : BF 3 := isFuncOnFormula ⊓ bdAllMem (&0) (bdAllMem (&0) (bdAllMem (&1)
    ((hp (&2) (&3) (&5) ⊓ hp (&2) (&4) (&5)) ⟹ (&3 =' &4))))
  let φD' : BF 3 := φD.substBound ![&0, &1, &2]
  have hφD (g : M) : φD'.Realize Empty.elim ![PA, PB, g] ↔ InjM PA PB g := by
    simp only [φD', φD, rsubst, comp_vecCons, comp_vecEmpty, BoundedFormula.realize_inf,
      BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, realize_isFuncOnFormula_iff,
      realize_bdAllMem, rhp, fin_snoc_empty, fin_snoc_cons, rbvar, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, ← relMem_iff, injM_iff, and_imp]
  obtain ⟨D, _, hD⟩ := zf_subset_of_formula φD' ![PA, PB] 𝒫Q
  have hD_iff (g : M) : RelMem g D ↔ InjM PA PB g := by
    rw [hD g, fin_snoc_cons, fin_snoc_cons, fin_snoc_empty, hφD g]
    refine ⟨And.right, fun hg ↦ ⟨(h𝒫Q g).mpr fun p hp ↦ ?_, hg⟩⟩
    obtain ⟨x, hx, z, hz, hpxz⟩ := ((funcOnM_iff PA PB g).mp (injM_func hg)).1 p hp
    exact relMem_of_hasPair (hQ'.1 x hx z hz) hpxz
  let φstep : BF 9 := bdExMem (&6)
    (shapeUpRelF (&0) (&1) (&3) (&4) (&5) (&7) (&9) ⊓
     shipOutRelF (&1) (&2) (&3) (&4) (&5) (&9) (&8))
  have hφstep (g g' : M) :
      φstep.Realize Empty.elim (Fin.snoc (Fin.snoc ![nM, A, B, PA, PB, e₀, D] g) g') ↔
      ∃ h : M, RelMem h D ∧ ShapeUpRelM nM A PA PB e₀ g h ∧ ShipOutRelM A B PA PB e₀ h g' := by
    simp only [φstep, realize_bdExMem, BoundedFormula.realize_inf, rshapeUpRel, rshipOutRel,
      fin_snoc_empty, fin_snoc_cons, rbvar, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, ← relMem_iff]
  obtain ⟨stepf, hstep, hstep_has⟩ := zf_func_of_unique φstep ![nM, A, B, PA, PB, e₀, D] D D
    fun g hgD ↦ by
      have hg := (hD_iff g).mp hgD
      obtain ⟨h, hh, hshape⟩ := exists_shapeUp hn he₀n hPB hg
      obtain ⟨g', hg', hship⟩ := exists_shipOut he₀n hPA hPB hh
      refine ⟨g', ⟨(hD_iff g').mpr hg', (hφstep g g').mpr ⟨h, (hD_iff h).mpr hh, hshape, hship⟩⟩,
        fun g'' ⟨hg''D, hφg''⟩ ↦ ?_⟩
      obtain ⟨h', hh'D, hshape', hship'⟩ := (hφstep g g'').mp hφg''
      have hh_eq : h' = h := funcOn_ext (injM_func ((hD_iff h').mp hh'D)) (injM_func hh)
        fun x z hx hz ↦ (hshape' x hx z hz).trans (hshape x hx z hz).symm
      rw [hh_eq] at hship'
      exact funcOn_ext (injM_func ((hD_iff g'').mp hg''D)) (injM_func hg') fun x z hx hz ↦
        (hship' x hx z hz).trans (hship x hx z hz).symm
  obtain ⟨F, hF, _, hFstep⟩ := zf_omega_iter hω ((hD_iff f).mpr hf) hstep
  have hF' := (funcOnM_iff ω D F).mp hF
  have hF_inj {k g : M} (hFk : HasPairM F k g) : InjM PA PB g := by
    obtain ⟨q, hqF, hq⟩ := (hasPairM_iff F k g).mp hFk
    obtain ⟨_, _, g'', hg''D, hqk⟩ := hF'.1 q hqF
    exact (hD_iff g).mp ((zf_pair_inj hq hqk).2 ▸ hg''D)
  have hF_step_rel {k ks g g' : M} (hk : IsFiniteOrdinalM k) (hks : SuccM k ks)
      (hFk : HasPairM F k g) (hFks : HasPairM F ks g') :
      ∃ h : M, InjM PA PB h ∧ ShapeUpRelM nM A PA PB e₀ g h ∧
        ShipOutRelM A B PA PB e₀ h g' := by
    have hksω := (hω' ks).mpr (zf_omega_succ_fin hk hks)
    have hgD := (hD_iff g).mpr (hF_inj hFk)
    have hg'D := (hD_iff g').mpr (hF_inj hFks)
    obtain ⟨g'', hg''D, hsg⟩ := ((funcOnM_iff D D stepf).mp hstep).2.1 g hgD
    have hFks'' := hFstep k ks g g'' hk hks hgD hg''D hFk hsg
    have hg_eq : g' = g'' := hF'.2.2 ks hksω g' hg'D g'' hg''D hFks hFks''
    rw [← hg_eq] at hsg
    obtain ⟨h, hhD, hsh, hsp⟩ := (hφstep g g').mp ((hstep_has g g' hgD hg'D).mp hsg)
    exact ⟨h, (hD_iff h).mp hhD, hsh, hsp⟩
  have hseq_ex : ∀ k i a : M, RelMem k ω → RelMem i nM → RelMem a A →
      ∃ j b : M, RelMem j nM ∧ RelMem b B ∧ HasSeqAtM F k i a j b := by
    intro k i a hk hi ha; obtain ⟨g, _, hFg⟩ := hF'.2.1 k hk
    obtain ⟨j, b, hj, hb, happ⟩ := appAt_exists hPA hPB (injM_func (hF_inj hFg)) hi ha
    exact ⟨j, b, hj, hb, g, hFg, happ⟩
  have hseq_func : ∀ {k i a j₁ b₁ j₂ b₂ : M}, RelMem k ω →
      HasSeqAtM F k i a j₁ b₁ → HasSeqAtM F k i a j₂ b₂ → j₁ = j₂ ∧ b₁ = b₂ := by
    intro k i a j₁ b₁ j₂ b₂ hk ⟨g₁, hF₁, ha₁⟩ ⟨g₂, hF₂, ha₂⟩
    have hg₁ := (hD_iff g₁).mpr (hF_inj hF₁); have hg₂ := (hD_iff g₂).mpr (hF_inj hF₂)
    have hg_eq : g₁ = g₂ := hF'.2.2 k hk g₁ hg₁ g₂ hg₂ hF₁ hF₂
    exact appAt_func hPA hPB (injM_func ((hD_iff g₁).mp hg₁)) ha₁ (hg_eq ▸ ha₂)
  have hseq_inj : ∀ {k i₁ a₁ i₂ a₂ j b : M}, RelMem k ω →
      HasSeqAtM F k i₁ a₁ j b → HasSeqAtM F k i₂ a₂ j b → i₁ = i₂ ∧ a₁ = a₂ := by
    intro k i₁ a₁ i₂ a₂ j b hk ⟨g₁, hF₁, ha₁⟩ ⟨g₂, hF₂, ha₂⟩
    have hg₁ := (hD_iff g₁).mpr (hF_inj hF₁); have hg₂ := (hD_iff g₂).mpr (hF_inj hF₂)
    have hg_eq : g₁ = g₂ := hF'.2.2 k hk g₁ hg₁ g₂ hg₂ hF₁ hF₂
    exact appAt_inj hPA hPB ((hD_iff g₁).mp hg₁) ha₁ (hg_eq ▸ ha₂)
  have hgood_stable : ∀ {k ks a b : M}, IsFiniteOrdinalM k → SuccM k ks →
      RelMem a A → RelMem b B → HasSeqAtM F k e₀ a e₀ b → HasSeqAtM F ks e₀ a e₀ b := by
    intro k ks a b hk hks ha hb ⟨g, hFk, happ⟩
    have hksω := (hω' ks).mpr (zf_omega_succ_fin hk hks)
    obtain ⟨g', _, hFks⟩ := hF'.2.1 ks hksω
    obtain ⟨h, _, hsh, hsp⟩ := hF_step_rel hk hks hFk hFks
    obtain ⟨p, q₀, hp, hq₀, hg0⟩ := happ
    have hpPA := relMem_of_hasPair (((prodM_iff nM A PA).mp hPA).1 e₀ he₀n a ha) hp
    have hq₀PB := relMem_of_hasPair (((prodM_iff nM B PB).mp hPB).1 e₀ he₀n b hb) hq₀
    have hhpq : HasPairM h p q₀ := (hsh p hpPA q₀ hq₀PB).mpr
      ⟨q₀, hq₀PB, hg0, e₀, b, e₀, hq₀, hq₀, .inr ⟨.inl ⟨a, ha, p, q₀, hp, hq₀, hg0⟩, rfl⟩⟩
    have hgpq : HasPairM g' p q₀ := (hsp p hpPA q₀ hq₀PB).mpr ⟨p, hpPA,
      ⟨e₀, a, e₀, a, hp, hp, .inl ⟨rfl, e₀, b, ⟨p, q₀, hp, hq₀, hhpq⟩, .inl ⟨rfl, rfl, rfl⟩⟩⟩,
      hhpq⟩
    exact ⟨g', hFks, p, q₀, hp, hq₀, hgpq⟩
  have hgood_le : ∀ {k m a b : M}, IsFiniteOrdinalM k → IsFiniteOrdinalM m →
      RelMem a A → RelMem b B → HasSeqAtM F k e₀ a e₀ b → (RelMem k m ∨ k = m) →
      HasSeqAtM F m e₀ a e₀ b := by
    intro k m a b hk hm ha hb hFk hkm
    let φG : BF 6 := (memFormula (&4) (&5) ⊔ (&4 =' &5)) ⟹
      hasSeqAtF (&0) (&5) (&1) (&2) (&1) (&3)
    have hφG (w : M) : φG.Realize Empty.elim ![F, e₀, a, b, k, w] ↔
        (RelMem k w ∨ k = w) → HasSeqAtM F w e₀ a e₀ b := by
      simp only [φG, BoundedFormula.realize_imp, BoundedFormula.realize_sup,
        BoundedFormula.realize_bdEqual, realize_memFormula, rhasSeqAt, rbvar, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, ← relMem_iff]
    refine (hφG m).mp (by
      have hind := zf_omega_induction φG ![F, e₀, a, b, k]
        (fun e he ↦ by
          rw [fin_snoc_cons, fin_snoc_cons, fin_snoc_cons, fin_snoc_cons, fin_snoc_cons,
            fin_snoc_empty]
          exact (hφG e).mpr fun hke ↦ by
            rcases hke with hlt | rfl
            · exact ((emptyM_iff e).mp he k hlt).elim
            · exact hFk)
        (fun m' s' hm' hms' ih ↦ by
          rw [fin_snoc_cons, fin_snoc_cons, fin_snoc_cons, fin_snoc_cons, fin_snoc_cons,
            fin_snoc_empty] at ih ⊢
          exact (hφG s').mpr fun hks' ↦ by
            rcases hks' with hlt | rfl
            · exact hgood_stable hm' hms' ha hb
                ((hφG m').mp ih (((succM_iff m' s').mp hms' k).mp hlt))
            · exact hFk) m hm
      simpa only [fin_snoc_cons, fin_snoc_empty] using hind) hkm
  let φAg : BF 5 := bdExMem (&0) (bdExMem (&1) (hasSeqAtF (&2) (&5) (&3) (&4) (&3) (&6)))
  obtain ⟨A_good, hAg_sub, hAg⟩ := zf_subset_of_formula φAg ![ω, B, F, e₀] A
  have hAg_iff (a : M) : RelMem a A_good ↔ RelMem a A ∧
      ∃ k : M, RelMem k ω ∧ ∃ b : M, RelMem b B ∧ HasSeqAtM F k e₀ a e₀ b := by
    rw [hAg a]; simp only [φAg, realize_bdExMem, rhasSeqAt, fin_snoc_empty, fin_snoc_cons, rbvar,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← relMem_iff]
  let φBg : BF 5 := bdExMem (&0) (bdExMem (&1) (hasSeqAtF (&2) (&5) (&3) (&6) (&3) (&4)))
  obtain ⟨B_good, hBg_sub, hBg⟩ := zf_subset_of_formula φBg ![ω, A, F, e₀] B
  have hBg_iff (b : M) : RelMem b B_good ↔ RelMem b B ∧
      ∃ k : M, RelMem k ω ∧ ∃ a : M, RelMem a A ∧ HasSeqAtM F k e₀ a e₀ b := by
    rw [hBg b]; simp only [φBg, realize_bdExMem, rhasSeqAt, fin_snoc_empty, fin_snoc_cons, rbvar,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← relMem_iff]
  obtain ⟨A_bad, hAb_iff⟩ := zf_sdiff A A_good
  have hbad_ne : ∀ {a k i b : M}, RelMem a A_bad → RelMem k ω → RelMem i nM → RelMem b B →
      HasSeqAtM F k e₀ a i b → i ≠ e₀ := by
    intro a k i b ha hk _ hb happ hie
    exact ((hAb_iff a).mp ha).2
      ((hAg_iff a).mpr ⟨((hAb_iff a).mp ha).1, k, hk, b, hb, hie ▸ happ⟩)
  have hbad_locks : ∀ {a k ks i b : M}, RelMem a A_bad → IsFiniteOrdinalM k → SuccM k ks →
      RelMem i nM → RelMem b B → HasSeqAtM F k e₀ a i b →
      ∃ a_good : M, RelMem a_good A ∧ HasSeqAtM F ks e₀ a_good e₀ b ∧
        HasSeqAtM F ks i a_good i b := by
    intro a k ks i b ha hk hks hi hb ⟨g, hFk, happ⟩
    have haA := ((hAb_iff a).mp ha).1
    have hkω := (hω' k).mpr hk; have hksω := (hω' ks).mpr (zf_omega_succ_fin hk hks)
    have hine : i ≠ e₀ := hbad_ne ha hkω hi hb ⟨g, hFk, happ⟩
    obtain ⟨g', _, hFks⟩ := hF'.2.1 ks hksω
    obtain ⟨h, _, hsh, hsp⟩ := hF_step_rel hk hks hFk hFks
    obtain ⟨p, q, hp, hq, hgpq⟩ := happ
    have hpPA := relMem_of_hasPair (((prodM_iff nM A PA).mp hPA).1 e₀ he₀n a haA) hp
    have hqPB := relMem_of_hasPair (((prodM_iff nM B PB).mp hPB).1 i hi b hb) hq
    have hhpq : HasPairM h p q := by
      by_cases h0 : HasSpadeAtM A e₀ g e₀ b
      · exact (hsh p hpPA q hqPB).mpr ⟨q, hqPB, hgpq, i, b, i, hq, hq, .inr ⟨.inl h0, rfl⟩⟩
      · have hex : ∃ j : M, RelMem j nM ∧ HasSpadeAtM A e₀ g j b :=
          ⟨i, hi, a, haA, p, q, hp, hq, hgpq⟩
        obtain ⟨j₀, hj₀⟩ := leftmostSpade_exists hn hex
        by_cases hij : i = j₀
        · obtain ⟨qe, hqe⟩ := zf_pair e₀ b
          have hqePB := relMem_of_hasPair (((prodM_iff nM B PB).mp hPB).1 e₀ he₀n b hb) hqe
          have hh0 : HasPairM h p qe := (hsh p hpPA qe hqePB).mpr
            ⟨q, hqPB, hgpq, i, b, e₀, hq, hqe, .inl ⟨h0, j₀, hj₀, .inr (.inl ⟨hij, rfl⟩)⟩⟩
          have hg'0 : HasPairM g' p qe := (hsp p hpPA qe hqePB).mpr
            ⟨p, hpPA, ⟨e₀, a, e₀, a, hp, hp, .inl ⟨rfl, e₀, b, ⟨p, qe, hp, hqe, hh0⟩,
              .inl ⟨rfl, rfl, rfl⟩⟩⟩, hh0⟩
          exact (((hAb_iff a).mp ha).2 ((hAg_iff a).mpr
            ⟨haA, ks, hksω, b, hb, g', hFks, p, qe, hp, hqe, hg'0⟩)).elim
        · exact (hsh p hpPA q hqPB).mpr
            ⟨q, hqPB, hgpq, i, b, i, hq, hq, .inl ⟨h0, j₀, hj₀, .inr (.inr ⟨hine, hij, rfl⟩)⟩⟩
    obtain ⟨a_good, ha_good, p₀, q₀, hp₀, hq₀, hhp₀q₀⟩ :=
      shapeUp_inv hn he₀n hPA hPB hsh hi hb ⟨a, haA, p, q, hp, hq, hhpq⟩
    have hp₀PA := relMem_of_hasPair (((prodM_iff nM A PA).mp hPA).1 e₀ he₀n a_good ha_good) hp₀
    have hq₀PB := relMem_of_hasPair (((prodM_iff nM B PB).mp hPB).1 e₀ he₀n b hb) hq₀
    have hg'0 : HasPairM g' p₀ q₀ := (hsp p₀ hp₀PA q₀ hq₀PB).mpr
      ⟨p₀, hp₀PA, ⟨e₀, a_good, e₀, a_good, hp₀, hp₀,
        .inl ⟨rfl, e₀, b, ⟨p₀, q₀, hp₀, hq₀, hhp₀q₀⟩, .inl ⟨rfl, rfl, rfl⟩⟩⟩, hhp₀q₀⟩
    obtain ⟨pi, hpi⟩ := zf_pair i a_good
    have hpiPA := relMem_of_hasPair (((prodM_iff nM A PA).mp hPA).1 i hi a_good ha_good) hpi
    have hg'i : HasPairM g' pi q := (hsp pi hpiPA q hqPB).mpr ⟨p, hpPA,
      ⟨i, a_good, e₀, a, hpi, hp, .inr ⟨hine, .inl ⟨b, hb, a, haA,
        ⟨p₀, q₀, hp₀, hq₀, hhp₀q₀⟩, ⟨p, q, hp, hq, hhpq⟩, rfl, rfl⟩⟩⟩, hhpq⟩
    exact ⟨a_good, ha_good, ⟨g', hFks, p₀, q₀, hp₀, hq₀, hg'0⟩, ⟨g', hFks, pi, q, hpi, hq, hg'i⟩⟩
  have hlocked : ∀ {k m i a_good b : M}, IsFiniteOrdinalM k → IsFiniteOrdinalM m →
      RelMem i nM → i ≠ e₀ → RelMem a_good A → RelMem b B →
      HasSeqAtM F k e₀ a_good e₀ b → HasSeqAtM F k i a_good i b → (RelMem k m ∨ k = m) →
      HasSeqAtM F m i a_good i b := by
    intro k m i a_good b hk hm hi hine ha_good hb hgood hspot hkm
    let φL : BF 7 := (memFormula (&5) (&6) ⊔ (&5 =' &6)) ⟹
      hasSeqAtF (&0) (&6) (&2) (&3) (&2) (&4)
    have hφL (w : M) : φL.Realize Empty.elim ![F, e₀, i, a_good, b, k, w] ↔
        (RelMem k w ∨ k = w) → HasSeqAtM F w i a_good i b := by
      simp only [φL, BoundedFormula.realize_imp, BoundedFormula.realize_sup,
        BoundedFormula.realize_bdEqual, realize_memFormula, rhasSeqAt, rbvar,
        Matrix.cons_val_zero, Matrix.cons_val, ← relMem_iff]
    refine (hφL m).mp (by
      have hind := zf_omega_induction φL ![F, e₀, i, a_good, b, k]
        (fun e he ↦ by
          rw [fin_snoc_cons, fin_snoc_cons, fin_snoc_cons, fin_snoc_cons, fin_snoc_cons,
            fin_snoc_cons, fin_snoc_empty]
          exact (hφL e).mpr fun hke ↦ by
            rcases hke with hlt | rfl
            · exact ((emptyM_iff e).mp he k hlt).elim
            · exact hspot)
        (fun m' s' hm' hms' ih ↦ by
          rw [fin_snoc_cons, fin_snoc_cons, fin_snoc_cons, fin_snoc_cons, fin_snoc_cons,
            fin_snoc_cons, fin_snoc_empty] at ih ⊢
          refine (hφL s').mpr fun hks' ↦ ?_
          rcases hks' with hlt | rfl
          · have hkm' : RelMem k m' ∨ k = m' := ((succM_iff m' s').mp hms' k).mp hlt
            obtain ⟨gm, hFm, happm⟩ := (hφL m').mp ih hkm'
            obtain ⟨gm0, hFm0, happm0⟩ := hgood_le hk hm' ha_good hb hgood hkm'
            have hm'ω := (hω' m').mpr hm'; have hs'ω := (hω' s').mpr (zf_omega_succ_fin hm' hms')
            have hgm_eq : gm0 = gm :=
              hF'.2.2 m' hm'ω gm0 ((hD_iff gm0).mpr (hF_inj hFm0))
                gm ((hD_iff gm).mpr (hF_inj hFm)) hFm0 hFm
            rw [hgm_eq] at happm0
            obtain ⟨gs, _, hFs⟩ := hF'.2.1 s' hs'ω
            obtain ⟨h, hh, hsh, hsp⟩ := hF_step_rel hm' hms' hFm hFs
            obtain ⟨p₀, q₀, hp₀, hq₀, hgm0⟩ := happm0
            obtain ⟨pi, qi, hpi, hqi, hgmi⟩ := happm
            have hp₀PA :=
              relMem_of_hasPair (((prodM_iff nM A PA).mp hPA).1 e₀ he₀n a_good ha_good) hp₀
            have hq₀PB := relMem_of_hasPair (((prodM_iff nM B PB).mp hPB).1 e₀ he₀n b hb) hq₀
            have hpiPA := relMem_of_hasPair (((prodM_iff nM A PA).mp hPA).1 i hi a_good ha_good) hpi
            have hqiPB := relMem_of_hasPair (((prodM_iff nM B PB).mp hPB).1 i hi b hb) hqi
            have hsp0 : HasSpadeAtM A e₀ gm e₀ b := ⟨a_good, ha_good, p₀, q₀, hp₀, hq₀, hgm0⟩
            have hh0 : HasPairM h p₀ q₀ := (hsh p₀ hp₀PA q₀ hq₀PB).mpr
              ⟨q₀, hq₀PB, hgm0, e₀, b, e₀, hq₀, hq₀, .inr ⟨.inl hsp0, rfl⟩⟩
            have hhi : HasPairM h pi qi := (hsh pi hpiPA qi hqiPB).mpr
              ⟨qi, hqiPB, hgmi, i, b, i, hqi, hqi, .inr ⟨.inl hsp0, rfl⟩⟩
            have hno : ¬ ∃ b' : M, RelMem b' B ∧ ∃ a' : M, RelMem a' A ∧
                AppAtM h e₀ a_good e₀ b' ∧ AppAtM h e₀ a' i b' := by
              rintro ⟨b', _, a', _, ha0', hai'⟩
              obtain ⟨_, rfl⟩ :=
                appAt_func hPA hPB (injM_func hh) ⟨p₀, q₀, hp₀, hq₀, hh0⟩ ha0'
              exact hine (appAt_inj hPA hPB hh hai' ⟨pi, qi, hpi, hqi, hhi⟩).1.symm
            have hgi : HasPairM gs pi qi := (hsp pi hpiPA qi hqiPB).mpr
              ⟨pi, hpiPA, ⟨i, a_good, i, a_good, hpi, hpi, .inr ⟨hine, .inr ⟨hno, rfl, rfl⟩⟩⟩, hhi⟩
            exact ⟨gs, hFs, pi, qi, hpi, hqi, hgi⟩
          · exact hspot) m hm
      simpa only [fin_snoc_cons, fin_snoc_empty] using hind) hkm
  have hbad_disj : ∀ {a₁ a₂ k₁ k₂ i b : M}, RelMem a₁ A_bad → RelMem a₂ A_bad →
      IsFiniteOrdinalM k₁ → IsFiniteOrdinalM k₂ → RelMem i nM → RelMem b B →
      HasSeqAtM F k₁ e₀ a₁ i b → HasSeqAtM F k₂ e₀ a₂ i b → a₁ = a₂ ∧ k₁ = k₂ := by
    intro a₁ a₂ k₁ k₂ i b ha₁ ha₂ hk₁ hk₂ hi hb hs₁ hs₂
    rcases zf_omega_trichotomy hk₁ hk₂ with h12 | rfl | h21
    · obtain ⟨ks, hks⟩ := zf_succ k₁
      obtain ⟨a_good, ha_good, hgood, hspot⟩ := hbad_locks ha₁ hk₁ hks hi hb hs₁
      have hle : RelMem ks k₂ ∨ ks = k₂ := zf_omega_succ_le_of_lt hks hk₂ h12
      have hlock := hlocked (zf_omega_succ_fin hk₁ hks) hk₂ hi
        (hbad_ne ha₁ ((hω' k₁).mpr hk₁) hi hb hs₁) ha_good hb hgood hspot hle
      exact (hbad_ne ha₁ ((hω' k₁).mpr hk₁) hi hb hs₁
        (hseq_inj ((hω' k₂).mpr hk₂) hlock hs₂).1).elim
    · exact ⟨(hseq_inj ((hω' k₁).mpr hk₁) hs₁ hs₂).2, rfl⟩
    · obtain ⟨ks, hks⟩ := zf_succ k₂
      obtain ⟨a_good, ha_good, hgood, hspot⟩ := hbad_locks ha₂ hk₂ hks hi hb hs₂
      have hle : RelMem ks k₁ ∨ ks = k₁ := zf_omega_succ_le_of_lt hks hk₁ h21
      have hlock := hlocked (zf_omega_succ_fin hk₂ hks) hk₁ hi
        (hbad_ne ha₂ ((hω' k₂).mpr hk₂) hi hb hs₂) ha_good hb hgood hspot hle
      exact (hbad_ne ha₂ ((hω' k₂).mpr hk₂) hi hb hs₂
        (hseq_inj ((hω' k₁).mpr hk₁) hlock hs₁).1).elim
  let φgood : BF 5 := bdExMem (&0) (hasSeqAtF (&1) (&5) (&2) (&3) (&2) (&4))
  obtain ⟨φg, hφg⟩ := zf_inj_of_unique φgood ![ω, F, e₀] A_good B_good
    (fun a ha ↦ by
      obtain ⟨haA, k, hk, b, hbB, happ⟩ := (hAg_iff a).mp ha
      have hbBg : RelMem b B_good := (hBg_iff b).mpr ⟨hbB, k, hk, a, haA, happ⟩
      refine ⟨b, ⟨hbBg, by
        simpa only [φgood, realize_bdExMem, rhasSeqAt, fin_snoc_empty, fin_snoc_cons, rbvar,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← relMem_iff]
          using ⟨k, hk, happ⟩⟩, fun b' ⟨hb'Bg, hφ'⟩ ↦ ?_⟩
      obtain ⟨k', hk', happ'⟩ := by
        simpa only [φgood, realize_bdExMem, rhasSeqAt, fin_snoc_empty, fin_snoc_cons, rbvar,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← relMem_iff] using hφ'
      have hb'B := (subsetM_iff B_good B).mp hBg_sub b' hb'Bg
      rcases zf_omega_trichotomy ((hω' k).mp hk) ((hω' k').mp hk') with hkk' | rfl | hk'k
      · exact (hseq_func hk'
          (hgood_le ((hω' k).mp hk) ((hω' k').mp hk') haA hbB happ (.inl hkk')) happ').2.symm
      · exact (hseq_func hk happ' happ).2
      · exact (hseq_func hk happ
          (hgood_le ((hω' k').mp hk') ((hω' k).mp hk) haA hb'B happ' (.inl hk'k))).2.symm)
    (fun a₁ a₂ b ha₁ ha₂ hb h1 h2 ↦ by
      obtain ⟨k₁, hk₁, happ₁⟩ := by
        simpa only [φgood, realize_bdExMem, rhasSeqAt, fin_snoc_empty, fin_snoc_cons, rbvar,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← relMem_iff] using h1
      obtain ⟨k₂, hk₂, happ₂⟩ := by
        simpa only [φgood, realize_bdExMem, rhasSeqAt, fin_snoc_empty, fin_snoc_cons, rbvar,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← relMem_iff] using h2
      have ha₁A := (subsetM_iff A_good A).mp hAg_sub a₁ ha₁
      have ha₂A := (subsetM_iff A_good A).mp hAg_sub a₂ ha₂
      have hbB := (subsetM_iff B_good B).mp hBg_sub b hb
      rcases zf_omega_trichotomy ((hω' k₁).mp hk₁) ((hω' k₂).mp hk₂) with h12 | rfl | h21
      · exact (hseq_inj hk₂
          (hgood_le ((hω' k₁).mp hk₁) ((hω' k₂).mp hk₂) ha₁A hbB happ₁ (.inl h12)) happ₂).2
      · exact (hseq_inj hk₁ happ₁ happ₂).2
      · exact (hseq_inj hk₁ happ₁
          (hgood_le ((hω' k₂).mp hk₂) ((hω' k₁).mp hk₁) ha₂A hbB happ₂ (.inl h21))).2)
  obtain ⟨se₀, hse₀⟩ := zf_sing e₀; have hse₀' := (singM_iff e₀ se₀).mp hse₀
  obtain ⟨nM', hnM'⟩ := zf_sdiff nM se₀
  have hnM'_iff (z : M) : RelMem z nM' ↔ RelMem z nM ∧ z ≠ e₀ := by rw [hnM', hse₀']
  obtain ⟨Pbadω, hPbadω⟩ := zf_prod A_bad ω; have hPbadω' := (prodM_iff A_bad ω Pbadω).mp hPbadω
  obtain ⟨PnB, hPnB⟩ := zf_prod nM' B_good; have hPnB' := (prodM_iff nM' B_good PnB).mp hPnB
  obtain ⟨PmB, hPmB⟩ := zf_prod mM B_good
  let φch : BF 4 := ∃' ∃' ∃' ∃'
    (kp (&4) (&5) (&2) ⊓ kp (&6) (&7) (&3) ⊓ hasSeqAtF (&0) (&5) (&1) (&4) (&6) (&7))
  have hφch (x y : M) : φch.Realize Empty.elim (Fin.snoc (Fin.snoc ![F, e₀] x) y) ↔
      ∃ a k i b : M, PairM a k x ∧ PairM i b y ∧ HasSeqAtM F k e₀ a i b := by
    simp only [φch, BoundedFormula.realize_ex, BoundedFormula.realize_inf, rkp, rhasSeqAt,
      fin_snoc_empty, fin_snoc_cons, rbvar, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, and_assoc]
  obtain ⟨fch, hfch⟩ := zf_inj_of_unique φch ![F, e₀] Pbadω PnB
    (fun x hx ↦ by
      obtain ⟨a, ha, k, hk, hpx⟩ := hPbadω'.2 x hx
      have haA := ((hAb_iff a).mp ha).1
      obtain ⟨i, b, hi, hb, happ⟩ := hseq_ex k e₀ a hk he₀n haA
      have hine := hbad_ne ha hk hi hb happ
      obtain ⟨ks, hks⟩ := zf_succ k
      obtain ⟨a_good, ha_good, hgood, _⟩ := hbad_locks ha ((hω' k).mp hk) hks hi hb happ
      have hbBg : RelMem b B_good :=
        (hBg_iff b).mpr ⟨hb, ks, (hω' ks).mpr (zf_omega_succ_fin ((hω' k).mp hk) hks),
          a_good, ha_good, hgood⟩
      obtain ⟨y, hy⟩ := zf_pair i b
      refine ⟨y, ⟨relMem_of_hasPair (hPnB'.1 i ((hnM'_iff i).mpr ⟨hi, hine⟩) b hbBg) hy,
        (hφch x y).mpr ⟨a, k, i, b, hpx, hy, happ⟩⟩, fun y' ⟨_, hy'⟩ ↦ ?_⟩
      obtain ⟨a', k', i', b', hpx', hy'', happ'⟩ := (hφch x y').mp hy'
      obtain ⟨rfl, rfl⟩ := zf_pair_inj hpx hpx'
      obtain ⟨rfl, rfl⟩ := hseq_func hk happ' happ
      exact zf_pair_uniq hy'' hy)
    (fun x₁ x₂ y hx₁ hx₂ _ h1 h2 ↦ by
      obtain ⟨a₁, k₁, i₁, b₁, hpx₁, hy₁, happ₁⟩ := (hφch x₁ y).mp h1
      obtain ⟨a₂, k₂, i₂, b₂, hpx₂, hy₂, happ₂⟩ := (hφch x₂ y).mp h2
      obtain ⟨rfl, rfl⟩ := zf_pair_inj hy₁ hy₂
      obtain ⟨a₁', ha₁, k₁', hk₁, hpx₁'⟩ := hPbadω'.2 x₁ hx₁
      obtain ⟨rfl, rfl⟩ := zf_pair_inj hpx₁ hpx₁'
      obtain ⟨a₂', ha₂, k₂', hk₂, hpx₂'⟩ := hPbadω'.2 x₂ hx₂
      obtain ⟨rfl, rfl⟩ := zf_pair_inj hpx₂ hpx₂'
      have ⟨g, hFk, happg⟩ := happ₁
      obtain ⟨_, _, hi₂, hb₂⟩ := appAt_mem hPA hPB (injM_func (hF_inj hFk)) happg
      obtain ⟨rfl, rfl⟩ := hbad_disj ha₁ ha₂ ((hω' k₁).mp hk₁) ((hω' k₂).mp hk₂)
        hi₂ hb₂ happ₁ happ₂
      exact zf_pair_uniq hpx₁ hpx₂)
  let φsh : BF 4 := ((&2 =' &0) ⊓ (&3 =' &1)) ⊔ (∼(&2 =' &0) ⊓ (&3 =' &2))
  have hφsh (w z : M) : φsh.Realize Empty.elim (Fin.snoc (Fin.snoc ![mM, e₀] w) z) ↔
      (w = mM ∧ z = e₀) ∨ (w ≠ mM ∧ z = w) := by
    simp only [φsh, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
      BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, fin_snoc_empty, fin_snoc_cons,
      rbvar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have he₀m : RelMem e₀ mM := zf_omega_zero_mem hm hmne he₀
  obtain ⟨fsh, hfsh⟩ := zf_inj_of_unique φsh ![mM, e₀] nM' mM
    (fun w hw ↦ by
      have hwn := ((hnM'_iff w).mp hw).1
      by_cases hwm : w = mM
      · exact ⟨e₀, ⟨he₀m, (hφsh w e₀).mpr (.inl ⟨hwm, rfl⟩)⟩, fun z ⟨_, hz⟩ ↦ by
          rcases (hφsh w z).mp hz with ⟨_, rfl⟩ | ⟨hne, _⟩
          · rfl
          · exact (hne hwm).elim⟩
      · exact ⟨w, ⟨((hms' w).mp hwn).resolve_right hwm, (hφsh w w).mpr (.inr ⟨hwm, rfl⟩)⟩,
          fun z ⟨_, hz⟩ ↦ by
            rcases (hφsh w z).mp hz with ⟨heq, _⟩ | ⟨_, rfl⟩
            · exact (hwm heq).elim
            · rfl⟩)
    (fun w₁ w₂ z hw₁ hw₂ _ h1 h2 ↦ by
      rcases (hφsh w₁ z).mp h1 with ⟨hw₁m, hz₁⟩ | ⟨_, hz₁⟩ <;>
        rcases (hφsh w₂ z).mp h2 with ⟨hw₂m, hz₂⟩ | ⟨_, hz₂⟩
      · exact hw₁m.trans hw₂m.symm
      · exact (((hnM'_iff w₂).mp hw₂).2 (hz₂.symm.trans hz₁)).elim
      · exact (((hnM'_iff w₁).mp hw₁).2 (hz₁.symm.trans hz₂)).elim
      · exact hz₁.symm.trans hz₂)
  obtain ⟨fidBg, hfidBg⟩ := zf_inj_refl B_good
  obtain ⟨fpm, hfpm⟩ := zf_inj_prod_map hfsh hfidBg hPnB hPmB
  obtain ⟨fch', hfch', _⟩ := zf_inj_comp hfch hfpm
  have hsw_prod : SwallowsM A_bad PmB := (zf_swallows_iff_prod_omega hω hPbadω).mpr ⟨fch', hfch'⟩
  obtain ⟨z0, z1, Ssw, fsw, hSsw, hfsw⟩ := zf_swallows_of_fin_mul_right hm hmne hPmB hsw_prod
  obtain ⟨w0, w1, SbadAg, hSbadAg⟩ := zf_disjointSum A_bad A_good
  obtain ⟨fsplit, hfsplit⟩ := zf_inj_split_subset hAb_iff hSbadAg
  obtain ⟨fidAb, hfidAb⟩ := zf_inj_refl A_bad
  obtain ⟨fmap, hfmap⟩ := zf_inj_disjointSum_map hfidAb hφg hSbadAg hSsw
  obtain ⟨fsubB, hfsubB⟩ := zf_inj_of_subset hBg_sub
  obtain ⟨g₁, hg₁, _⟩ := zf_inj_comp hfsplit hfmap
  obtain ⟨g₂, hg₂, _⟩ := zf_inj_comp hg₁ hfsw
  obtain ⟨g, hg, _⟩ := zf_inj_comp hg₂ hfsubB
  exact ⟨g, hg⟩

end ShortSeqCancel

/-- Choice-free Doyle--Qiu short-sequence cancellation inside any model `M` of `zfTheory`:
if `nM` is a nonempty finite ordinal and `nM × A ↪ nM × B`, then `A ↪ B`. -/
theorem zf_shortSeq_cancel {M : Type*} [Language.setTheory.Structure M] [M ⊨ zfTheory]
    {nM A B PA PB f : M} (hn : IsFiniteOrdinalM nM) (hne : ¬ EmptyM nM)
    (hPA : ProdM nM A PA) (hPB : ProdM nM B PB) (hf : InjM PA PB f) : ∃ g : M, InjM A B g := by
  obtain ⟨mM, hm, hms, _⟩ := zf_omega_pred hn hne
  obtain ⟨e₀, he₀⟩ := zf_empty (M := M)
  by_cases hm_e : EmptyM mM
  · have h1 : NatM 1 nM := (natM_succ_iff 0 nM).mpr ⟨mM, (natM_zero_iff mM).mpr hm_e, hms⟩
    obtain ⟨g₁, hg₁⟩ := (equinM_iff A PA).mp (zf_bij_symm (zf_prod_one_equin h1 hPA))
    obtain ⟨g₂, hg₂⟩ := (equinM_iff PB B).mp (zf_prod_one_equin h1 hPB)
    obtain ⟨h₁, hh₁, _⟩ := zf_inj_comp hg₁.injM hf
    obtain ⟨g, hg, _⟩ := zf_inj_comp hh₁ hg₂.injM
    exact ⟨g, hg⟩
  · obtain ⟨ω, hω⟩ := zf_omega_exists (M := M)
    exact zf_shortSeq_cancel_aux hn hm hms hm_e he₀ (zf_omega_zero_mem hn hne he₀) hPA hPB hf hω

/-! ### 5. Theorem 1 (`thm-shoe_division`) and Theorem 3 Backward Direction -/

section MainTheorems

/-- **Theorem 1** (`thm-shoe_division`) at any nonzero finite ordinal `nM` in `M ⊨ zfTheory`. -/
theorem zf_shoeDivision {M : Type*} [Language.setTheory.Structure M] [M ⊨ zfTheory]
    {nM : M} (hn : IsFiniteOrdinalM nM) (hne : ¬ EmptyM nM) :
    shoeDivisionAtFormula.Realize Empty.elim ![nM] := by
  refine (realize_shoeDivisionAtFormula_iff nM).mpr fun A B PA PB hPA hPB hEq ↦ ?_
  obtain ⟨P'A, hP'A, hEA⟩ := zf_prod_comm hPA
  obtain ⟨P'B, hP'B, hEB⟩ := zf_prod_comm hPB
  have hE : EquinM P'A P'B := zf_bij_trans (zf_bij_symm hEA) (zf_bij_trans hEq hEB)
  obtain ⟨fAB, hfAB⟩ := (equinM_iff P'A P'B).mp hE
  obtain ⟨fBA, hfBA, _⟩ := zf_func_inv hfAB
  obtain ⟨g₁, hg₁⟩ := zf_shortSeq_cancel hn hne hP'A hP'B hfAB.injM
  obtain ⟨g₂, hg₂⟩ := zf_shortSeq_cancel hn hne hP'B hP'A hfBA.injM
  exact zf_cantor_bernstein hg₁ hg₂

/-- Every model `M ⊨ zfTheory` satisfies the universal omega-quantified shoe-division sentence. -/
theorem models_shoeDivisionOmegaSentence (M : Type*) [Language.setTheory.Structure M]
    [M ⊨ zfTheory] : M ⊨ shoeDivisionOmegaSentence :=
  (realize_shoeDivisionOmegaSentence_iff M).mpr fun nM hn hne ↦
    (realize_shoeDivisionAtFormula_iff nM).mp (zf_shoeDivision hn hne)

/-- Syntactic provability of universal finite-ordinal shoe division in `zfTheory`. -/
theorem provable_shoeDivisionOmega : Theory.Provable zfTheory shoeDivisionOmegaSentence :=
  (Theory.provable_iff_models zfTheory shoeDivisionOmegaSentence).mpr
    (Theory.models_sentence_iff.mpr fun M ↦ models_shoeDivisionOmegaSentence M)

/-- Syntactic provability of shoe division by `n ≥ 1` in `zfTheory`. -/
theorem provable_shoeDivision {n : ℕ} (hn : 1 ≤ n) :
    Theory.Provable zfTheory (shoeDivisionSentence n) := by
  refine (Theory.provable_iff_models zfTheory (shoeDivisionSentence n)).mpr
    (Theory.models_sentence_iff.mpr fun M ↦ ?_)
  refine (realize_shoeDivisionSentence_iff M n).mpr fun nM hnM ↦ ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨y, _, hsy⟩ := (natM_succ_iff k nM).mp hnM
  have hne : ¬ EmptyM nM := fun he ↦
    (emptyM_iff nM).mp he y (((succM_iff y nM).mp hsy y).mpr (.inr rfl))
  exact (realize_shoeDivisionAtFormula_iff nM).mp
    (zf_shoeDivision (isFiniteOrdinal_of_nat hnM) hne)

/-- **Theorem 3 (backward direction)**: inside any model of `zfTheory`, if multiplication by `nM`
equals repeated addition of `nM`, then sock division by `nM` holds. -/
theorem zf_mulEqRepeatedAdd_imp_sockDivision {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ zfTheory] {nM : M} (hn : IsFiniteOrdinalM nM) (hne : ¬ EmptyM nM) :
    mulEqRepeatedAddAtFormula.Realize Empty.elim ![nM] →
      sockDivisionAtFormula.Realize Empty.elim ![nM] := by
  intro hmul
  have hmul' := (realize_mulEqRepeatedAddAtFormula_iff nM).mp hmul
  refine (realize_sockDivisionAtFormula_iff nM).mpr fun A B X Y UX UY hX hY hUX hUY hU ↦ ?_
  obtain ⟨PA, hPA⟩ := zf_prod A nM; obtain ⟨PB, hPB⟩ := zf_prod B nM
  have hPA_eq : EquinM PA PB := zf_bij_trans
    (zf_bij_symm (hmul' A X UX PA hX hUX hPA))
    (zf_bij_trans hU (hmul' B Y UY PB hY hUY hPB))
  exact (realize_shoeDivisionAtFormula_iff nM).mp (zf_shoeDivision hn hne) A B PA PB hPA hPB hPA_eq

/-- Syntactic provability in `zfTheory` of the backward implication of Theorem 3 for `n ≥ 1`. -/
theorem provable_mulEqRepeatedAdd_imp_sockDivision {n : ℕ} (hn : 1 ≤ n) :
    Theory.Provable zfTheory (mulEqRepeatedAddSentence n ⟹ sockDivisionSentence n) := by
  refine (Theory.provable_iff_models zfTheory
    (mulEqRepeatedAddSentence n ⟹ sockDivisionSentence n)).mpr
    (Theory.models_sentence_iff.mpr fun M ↦ ?_)
  rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_imp]
  intro hmul
  refine (realize_sockDivisionSentence_iff M n).mpr fun nM hnM ↦ ?_
  obtain ⟨k, hk_eq⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨y, _, hsy⟩ := (natM_succ_iff k nM).mp (hk_eq ▸ hnM)
  have hne : ¬ EmptyM nM := fun he ↦
    (emptyM_iff nM).mp he y (((succM_iff y nM).mp hsy y).mpr (.inr rfl))
  have hmulAt : mulEqRepeatedAddAtFormula.Realize Empty.elim ![nM] :=
    (realize_mulEqRepeatedAddAtFormula_iff nM).mpr
      ((realize_mulEqRepeatedAddSentence_iff M n).mp hmul nM hnM)
  exact (realize_sockDivisionAtFormula_iff nM).mp
    (zf_mulEqRepeatedAdd_imp_sockDivision (isFiniteOrdinal_of_nat hnM) hne hmulAt)

end MainTheorems

end Papers.arxiv_2309_11634
