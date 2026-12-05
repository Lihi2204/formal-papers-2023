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

public import Papers.arxiv_2309_11634.ZFSentences

/-!
# Internal Set Builders, Cantor–Bernstein, and Finite-Ordinal Recursion in `zfTheory`

Internal `ZF` constructions over any model `M : Type*` of `zfTheory` (`[M ⊨ zfTheory]`):

- Set builders & uniqueness (`zf_empty_uniq`, `zf_pair_uniq`, `zf_sdiff`, `zf_prod`,
  `zf_disjointSum`, `zf_funcOn_comp`, `zf_inj_comp`, `zf_func_inv`, `zf_bij_refl`,
  `zf_bij_symm`, `zf_bij_trans`).
- Unique von Neumann natural numbers & `ω_M` (`zf_omega_exists`, `zf_nat_exists`,
  `zf_omega_induction`, `zf_omega_linear`).
- Choice-free internal Cantor–Bernstein (`zf_cantor_bernstein`) via Knaster–Tarski fixed points.
- Choice-free finite-ordinal recursion (`zf_omega_rec`) for arbitrary first-order step formulas.

## Source correspondence

- `conway_dividing.tex`: internal `ZF` toolkit supporting
  Theorem 1 (`thm-shoe_division`, lines 55–82), Theorem 2 (`thm-sock_division`, lines 116–153),
  Theorem 3 (`thm-sock_multiplication`, lines 196–216), and §3 (lines 254–268).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_11634

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula

/-! ### 1. Substitution Helpers -/

section Helpers

private lemma fin_snoc0 {α : Type*} (a : α) :
    Fin.snoc (default : Fin 0 → α) a = ![a] := by ext i; fin_cases i; rfl
private lemma fin_snoc1 {α : Type*} (a b : α) :
    Fin.snoc ![a] b = ![a, b] := by ext i; fin_cases i <;> rfl
private lemma fin_snoc2 {α : Type*} (a b c : α) :
    Fin.snoc ![a, b] c = ![a, b, c] := by ext i; fin_cases i <;> rfl
private lemma fin_snoc3 {α : Type*} (a b c d : α) :
    Fin.snoc ![a, b, c] d = ![a, b, c, d] := by ext i; fin_cases i <;> rfl
private lemma fin_snoc4 {α : Type*} (a b c d e : α) :
    Fin.snoc ![a, b, c, d] e = ![a, b, c, d, e] := by ext i; fin_cases i <;> rfl
private lemma fin_snoc5 {α : Type*} (a b c d e f : α) :
    Fin.snoc ![a, b, c, d, e] f = ![a, b, c, d, e, f] := by ext i; fin_cases i <;> rfl
private lemma fin_snoc6 {α : Type*} (a b c d e f g : α) :
    Fin.snoc ![a, b, c, d, e, f] g = ![a, b, c, d, e, f, g] := by ext i; fin_cases i <;> rfl
private lemma fin_snoc7 {α : Type*} (a b c d e f g h : α) :
    Fin.snoc ![a, b, c, d, e, f, g] h = ![a, b, c, d, e, f, g, h] := by
  ext i; fin_cases i <;> rfl
private lemma fin_snoc8 {α : Type*} (a b c d e f g h i₀ : α) :
    Fin.snoc ![a, b, c, d, e, f, g, h] i₀ = ![a, b, c, d, e, f, g, h, i₀] := by
  ext i; fin_cases i <;> rfl
private lemma fin_snoc9 {α : Type*} (a b c d e f g h i₀ j : α) :
    Fin.snoc ![a, b, c, d, e, f, g, h, i₀] j = ![a, b, c, d, e, f, g, h, i₀, j] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_append {α : Type*} {k N : ℕ} (p : Fin k → α) (vs : Fin N → α) (w : α) :
    Fin.snoc (Fin.append p vs) w = Fin.append p (Fin.snoc vs w) := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · have hidx : (Fin.last (k.add N) : Fin (k + N + 1)) = Fin.natAdd k (Fin.last N) := Fin.ext rfl
    rw [Fin.snoc_last, hidx, Fin.append_right, Fin.snoc_last]
  · refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
    · have hidx : (Fin.castAdd N a).castSucc = Fin.castAdd (N + 1) a := Fin.ext rfl
      rw [Fin.snoc_castSucc, Fin.append_left, hidx, Fin.append_left]
    · have hidx : (Fin.natAdd k b).castSucc = Fin.natAdd k b.castSucc := Fin.ext rfl
      rw [Fin.snoc_castSucc, Fin.append_right, hidx, Fin.append_right, Fin.snoc_castSucc]

private lemma realize_bvar_M {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (xs : Fin k → M) (i : Fin k) :
    (&i : Language.setTheory.Term (Empty ⊕ Fin k)).realize (Sum.elim Empty.elim xs) = xs i := rfl

private lemma realize_subst1 {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (φ : Language.setTheory.BoundedFormula Empty 1)
    (t : Language.setTheory.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <| congrArg _ (funext fun i ↦ by fin_cases i; rfl)

private lemma realize_subst2 {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (φ : Language.setTheory.BoundedFormula Empty 2)
    (t₀ t₁ : Language.setTheory.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t₀, t₁]).Realize Empty.elim xs ↔ φ.Realize Empty.elim
      ![t₀.realize (Sum.elim Empty.elim xs), t₁.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg _ (funext fun i ↦ by fin_cases i <;> rfl)

private lemma realize_subst3 {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (φ : Language.setTheory.BoundedFormula Empty 3)
    (t₀ t₁ t₂ : Language.setTheory.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t₀, t₁, t₂]).Realize Empty.elim xs ↔ φ.Realize Empty.elim
      ![t₀.realize (Sum.elim Empty.elim xs), t₁.realize (Sum.elim Empty.elim xs),
        t₂.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg _ (funext fun i ↦ by fin_cases i <;> rfl)

private def substStep {k N : ℕ} (step : Language.setTheory.BoundedFormula Empty (k + 3))
    (tM tD tD' : Language.setTheory.Term (Empty ⊕ Fin (k + N))) :
    Language.setTheory.BoundedFormula Empty (k + N) :=
  step.substBound
    (Fin.snoc (Fin.snoc (Fin.snoc (fun i : Fin k ↦ &(Fin.castAdd N i)) tM) tD) tD')

private lemma realize_substStep {M : Type*} [Language.setTheory.Structure M] {k N : ℕ}
    (step : Language.setTheory.BoundedFormula Empty (k + 3))
    (tM tD tD' : Language.setTheory.Term (Empty ⊕ Fin (k + N)))
    (p : Fin k → M) (xs : Fin (k + N) → M)
    (hxs : ∀ i : Fin k, xs (Fin.castAdd N i) = p i) :
    (substStep step tM tD tD').Realize Empty.elim xs ↔
      step.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc p
        (tM.realize (Sum.elim Empty.elim xs)))
        (tD.realize (Sum.elim Empty.elim xs)))
        (tD'.realize (Sum.elim Empty.elim xs))) := by
  refine (realize_substBound _ _ _ _).trans <| iff_of_eq <| congrArg _ ?_
  ext i
  refine Fin.lastCases ?_ (Fin.lastCases ?_ (Fin.lastCases ?_ fun j ↦ ?_)) i
  · simp only [Fin.snoc_last]
  · simp only [Fin.snoc_castSucc, Fin.snoc_last]
  · simp only [Fin.snoc_castSucc, Fin.snoc_last]
  · simp only [Fin.snoc_castSucc]; exact hxs j

end Helpers

/-! ### 2. Internal Pair, Product, Function, Sum, and Bijection Builders -/

section BasicBuilders
variable {M : Type*} [Language.setTheory.Structure M] [hM : M ⊨ zfTheory]

/-- Uniqueness of the empty set in any model of `zfTheory`. -/
theorem zf_empty_uniq {e₁ e₂ : M} (h₁ : EmptyM e₁) (h₂ : EmptyM e₂) : e₁ = e₂ := by
  rw [emptyM_iff] at h₁ h₂
  exact zf_ext fun z ↦ ⟨fun h ↦ (h₁ z h).elim, fun h ↦ (h₂ z h).elim⟩

/-- Uniqueness of Kuratowski pairs in any model of `zfTheory`. -/
theorem zf_pair_uniq {a b p₁ p₂ : M} (h₁ : PairM a b p₁) (h₂ : PairM a b p₂) : p₁ = p₂ := by
  rw [pairM_iff] at h₁ h₂
  obtain ⟨u₁, v₁, hu₁, hv₁, hp₁⟩ := h₁; obtain ⟨u₂, v₂, hu₂, hv₂, hp₂⟩ := h₂
  have hu : u₁ = u₂ := zf_ext fun z ↦ (hu₁ z).trans (hu₂ z).symm
  have hv : v₁ = v₂ := zf_ext fun z ↦ (hv₁ z).trans (hv₂ z).symm
  exact zf_ext fun z ↦ (hp₁ z).trans (by rw [hu, hv, ← hp₂ z])

/-- Membership equivalence for Kuratowski pairs in a relation. -/
theorem hasPair_iff_uniq {a b p f : M} (hp : PairM a b p) :
    HasPairM f a b ↔ RelMem p f := by
  rw [hasPairM_iff]
  exact ⟨fun ⟨q, hqf, hq⟩ ↦ zf_pair_uniq hq hp ▸ hqf, fun hpf ↦ ⟨p, hpf, hp⟩⟩

/-- Extraction of raw membership from `HasPairM` and `PairM`. -/
theorem relMem_of_hasPair {a b p f : M} (hf : HasPairM f a b) (hp : PairM a b p) :
    RelMem p f := (hasPair_iff_uniq hp).mp hf

/-- Set difference `A \ B` in `M`. -/
theorem zf_sdiff (A B : M) : ∃ D : M, ∀ z : M, RelMem z D ↔ RelMem z A ∧ ¬ RelMem z B := by
  refine (zf_sep (k := 1) (∼(memFormula (&2) (&0))) ![B] A).imp fun D hD z ↦
    (hD z).trans (and_congr_right fun _ ↦ ?_)
  simp only [BoundedFormula.realize_not, realize_memFormula, fin_snoc1, fin_snoc2, realize_bvar_M,
    Matrix.cons_val_zero, Matrix.cons_val, ← relMem_iff]

/-- Cartesian product `A × B` in `M`. -/
theorem zf_prod (A B : M) : ∃ P : M, ProdM A B P := by
  obtain ⟨U, hU⟩ := zf_binUnion A B; rw [binUnionM_iff] at hU
  obtain ⟨P₁, hP₁⟩ := zf_powerset U; rw [powersetM_iff] at hP₁
  obtain ⟨P₂, hP₂⟩ := zf_powerset P₁; rw [powersetM_iff] at hP₂
  let φ : Language.setTheory.BoundedFormula Empty 4 :=
    bdExMem (&0) (bdExMem (&1) (isKuratowskiPairFormula.substBound ![&4, &5, &3]))
  obtain ⟨P, hP⟩ := zf_sep (k := 2) φ ![A, B] P₂
  have hmemP {a b p : M} (ha : RelMem a A) (hb : RelMem b B) (hp : PairM a b p) : RelMem p P₂ := by
    rw [pairM_iff] at hp
    obtain ⟨u, v, hu, hv, hpu⟩ := hp
    refine (hP₂ p).mpr fun w hw ↦ (hP₁ w).mpr fun t ht ↦ (hU t).mpr ?_
    rcases (hpu w).1 hw with rfl | rfl
    · exact .inl (((hu t).1 ht) ▸ ha)
    · exact ((hv t).1 ht).elim (fun e ↦ .inl (e ▸ ha)) (fun e ↦ .inr (e ▸ hb))
  have hφ (z : M) : φ.Realize Empty.elim (Fin.snoc (Fin.snoc ![A, B] P₂) z) ↔
      ∃ a : M, RelMem a A ∧ ∃ b : M, RelMem b B ∧ PairM a b z := by
    simp only [φ, realize_bdExMem, realize_subst3, fin_snoc2, fin_snoc3, fin_snoc4, fin_snoc5,
      realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ← pairM_iff_realize, ← relMem_iff]
  refine ⟨P, (prodM_iff _ _ _).mpr ⟨fun a ha b hb ↦ ?_, fun z hz ↦ (hφ z).mp ((hP z).mp hz).2⟩⟩
  obtain ⟨p, hp⟩ := zf_pair a b
  exact (hasPairM_iff P a b).mpr
    ⟨p, (hP p).mpr ⟨hmemP ha hb hp, (hφ p).mpr ⟨a, ha, b, hb, hp⟩⟩, hp⟩

/-- Uniqueness of `ProdM A B P` in `M`. -/
theorem zf_prod_uniq {A B P₁ P₂ : M} (h₁ : ProdM A B P₁) (h₂ : ProdM A B P₂) : P₁ = P₂ := by
  rw [prodM_iff] at h₁ h₂
  exact zf_ext fun z ↦
    ⟨fun hz ↦ let ⟨a, ha, b, hb, hp⟩ := h₁.2 z hz; relMem_of_hasPair (h₂.1 a ha b hb) hp,
     fun hz ↦ let ⟨a, ha, b, hb, hp⟩ := h₂.2 z hz; relMem_of_hasPair (h₁.1 a ha b hb) hp⟩

/-- Internal injectivity predicate `InjM A B f`. -/
def InjM (A B f : M) : Prop :=
  FuncOnM A B f ∧
  ∀ a₁ : M, RelMem a₁ A → ∀ a₂ : M, RelMem a₂ A → ∀ b : M, RelMem b B →
    HasPairM f a₁ b → HasPairM f a₂ b → a₁ = a₂

omit hM in
@[simp] theorem injM_iff (A B f : M) : InjM A B f ↔ FuncOnM A B f ∧
    ∀ a₁ : M, RelMem a₁ A → ∀ a₂ : M, RelMem a₂ A → ∀ b : M, RelMem b B →
      HasPairM f a₁ b → HasPairM f a₂ b → a₁ = a₂ := by rfl

omit hM in
theorem BijectionM.injM {A B f : M} (hf : BijectionM A B f) : InjM A B f := by
  rw [bijectionM_iff] at hf; exact ⟨hf.1, hf.2.1⟩

/-- Internal disjoint sum `A ⊕_M B = ({0} × A) ∪ ({1} × B)` with left/right markers `z0, z1`. -/
def DisjointSumM (A B z0 z1 S : M) : Prop :=
  EmptyM z0 ∧ SuccM z0 z1 ∧ z0 ≠ z1 ∧
  (∀ z : M, RelMem z S ↔
    (∃ a : M, RelMem a A ∧ PairM z0 a z) ∨ (∃ b : M, RelMem b B ∧ PairM z1 b z))

omit hM in
@[simp] theorem disjointSumM_iff (A B z0 z1 S : M) : DisjointSumM A B z0 z1 S ↔
    EmptyM z0 ∧ SuccM z0 z1 ∧ z0 ≠ z1 ∧ (∀ z : M, RelMem z S ↔
      (∃ a : M, RelMem a A ∧ PairM z0 a z) ∨ (∃ b : M, RelMem b B ∧ PairM z1 b z)) := by rfl

theorem zf_disjointSum (A B : M) : ∃ z0 z1 S : M, DisjointSumM A B z0 z1 S := by
  obtain ⟨z0, hz0⟩ := zf_empty (M := M); obtain ⟨z1, hz1⟩ := zf_succ z0
  obtain ⟨s0, hs0⟩ := zf_sing z0; obtain ⟨s1, hs1⟩ := zf_sing z1
  obtain ⟨P0, hP0⟩ := zf_prod s0 A; obtain ⟨P1, hP1⟩ := zf_prod s1 B
  obtain ⟨S, hS⟩ := zf_binUnion P0 P1
  have hz0' := (emptyM_iff z0).mp hz0; have hz1' := (succM_iff z0 z1).mp hz1
  have hs0' := (singM_iff z0 s0).mp hs0; have hs1' := (singM_iff z1 s1).mp hs1
  have hP0' := (prodM_iff s0 A P0).mp hP0; have hP1' := (prodM_iff s1 B P1).mp hP1
  have hS' := (binUnionM_iff P0 P1 S).mp hS
  have hne : z0 ≠ z1 := fun h ↦ hz0' z0 (h ▸ (hz1' z0).mpr (.inr rfl))
  refine ⟨z0, z1, S, hz0, hz1, hne, fun z ↦ (hS' z).trans ?_⟩
  refine ⟨fun h ↦ h.elim (fun hz ↦ ?_) (fun hz ↦ ?_),
    fun h ↦ h.elim (fun ⟨a, ha, hp⟩ ↦ ?_) (fun ⟨b, hb, hp⟩ ↦ ?_)⟩
  · obtain ⟨u, hu, a, ha, hp⟩ := hP0'.2 z hz; exact .inl ⟨a, ha, ((hs0' u).mp hu) ▸ hp⟩
  · obtain ⟨u, hu, b, hb, hp⟩ := hP1'.2 z hz; exact .inr ⟨b, hb, ((hs1' u).mp hu) ▸ hp⟩
  · exact .inl (relMem_of_hasPair (hP0'.1 z0 ((hs0' z0).mpr rfl) a ha) hp)
  · exact .inr (relMem_of_hasPair (hP1'.1 z1 ((hs1' z1).mpr rfl) b hb) hp)

/-- Identity bijection `A ≃ A` in `M`. -/
theorem zf_bij_refl (A : M) : EquinM A A := by
  obtain ⟨P, hP⟩ := zf_prod A A; rw [prodM_iff] at hP
  let φ : Language.setTheory.BoundedFormula Empty 3 :=
    bdExMem (&0) (isKuratowskiPairFormula.substBound ![&3, &3, &2])
  obtain ⟨idA, hidA⟩ := zf_sep (k := 1) φ ![A] P
  have hφ (z : M) : φ.Realize Empty.elim (Fin.snoc (Fin.snoc ![A] P) z) ↔
      ∃ a : M, RelMem a A ∧ PairM a a z := by
    simp only [φ, realize_bdExMem, realize_subst3, fin_snoc1, fin_snoc2, fin_snoc3,
      realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val, ← pairM_iff_realize, ← relMem_iff]
  have hhas (a b : M) : HasPairM idA a b ↔ RelMem a A ∧ a = b := by
    rw [hasPairM_iff]
    refine ⟨fun ⟨p, hp, hab⟩ ↦ ?_, fun ⟨ha, hEq⟩ ↦ ?_⟩
    · obtain ⟨a', ha, hpa⟩ := (hφ p).mp ((hidA p).mp hp).2
      obtain ⟨rfl, rfl⟩ := zf_pair_inj hab hpa; exact ⟨ha, rfl⟩
    · obtain ⟨p, hp⟩ := zf_pair a b; subst hEq
      exact ⟨p, (hidA p).mpr ⟨relMem_of_hasPair (hP.1 a ha a ha) hp, (hφ p).mpr ⟨a, ha, hp⟩⟩, hp⟩
  refine (equinM_iff _ _).mpr ⟨idA, (bijectionM_iff _ _ _).mpr ⟨(funcOnM_iff _ _ _).mpr
    ⟨fun p hp ↦ let ⟨a, ha, hpa⟩ := (hφ p).mp ((hidA p).mp hp).2; ⟨a, ha, a, ha, hpa⟩,
     fun a ha ↦ ⟨a, ha, (hhas a a).mpr ⟨ha, rfl⟩⟩,
     fun a _ b₁ _ b₂ _ h1 h2 ↦ ((hhas a b₁).mp h1).2.symm.trans ((hhas a b₂).mp h2).2⟩,
    fun a₁ _ a₂ _ b _ h1 h2 ↦ ((hhas a₁ b).mp h1).2.trans ((hhas a₂ b).mp h2).2.symm,
    fun b hb ↦ ⟨b, hb, (hhas b b).mpr ⟨hb, rfl⟩⟩⟩⟩

/-- Inverse bijection in `M`. -/
theorem zf_func_inv {A B f : M} (hf : BijectionM A B f) : ∃ g : M, BijectionM B A g ∧
    ∀ b a : M, RelMem b B → RelMem a A → (HasPairM g b a ↔ HasPairM f a b) := by
  rw [bijectionM_iff, funcOnM_iff] at hf
  obtain ⟨P, hP⟩ := zf_prod B A; rw [prodM_iff] at hP
  let φ : Language.setTheory.BoundedFormula Empty 5 :=
    bdExMem (&0) (bdExMem (&1) (isKuratowskiPairFormula.substBound ![&6, &5, &4] ⊓
      hasPairFormula.substBound ![&2, &5, &6]))
  obtain ⟨g, hg⟩ := zf_sep (k := 3) φ ![A, B, f] P
  have hφ (z : M) : φ.Realize Empty.elim (Fin.snoc (Fin.snoc ![A, B, f] P) z) ↔
      ∃ a : M, RelMem a A ∧ ∃ b : M, RelMem b B ∧ PairM b a z ∧ HasPairM f a b := by
    simp only [φ, realize_bdExMem, BoundedFormula.realize_inf, realize_subst3, fin_snoc3,
      fin_snoc4, fin_snoc5, fin_snoc6, realize_bvar_M, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, ← pairM_iff_realize, ← hasPairM_iff_realize,
      ← relMem_iff]
  have hhas (b a : M) : HasPairM g b a ↔ RelMem b B ∧ RelMem a A ∧ HasPairM f a b := by
    rw [hasPairM_iff]
    refine ⟨fun ⟨p, hp, hba⟩ ↦ ?_, fun ⟨hb, ha, hab⟩ ↦ ?_⟩
    · obtain ⟨a', ha', b', hb', hp', hf'⟩ := (hφ p).mp ((hg p).mp hp).2
      obtain ⟨rfl, rfl⟩ := zf_pair_inj hba hp'; exact ⟨hb', ha', hf'⟩
    · obtain ⟨p, hp⟩ := zf_pair b a
      exact ⟨p, (hg p).mpr ⟨relMem_of_hasPair (hP.1 b hb a ha) hp, (hφ p).mpr
        ⟨a, ha, b, hb, hp, hab⟩⟩, hp⟩
  refine ⟨g, (bijectionM_iff _ _ _).mpr ⟨(funcOnM_iff _ _ _).mpr
    ⟨fun p hp ↦ let ⟨a, ha, b, hb, hba, _⟩ := (hφ p).mp ((hg p).mp hp).2; ⟨b, hb, a, ha, hba⟩,
     fun b hb ↦ let ⟨a, ha, hab⟩ := hf.2.2 b hb; ⟨a, ha, (hhas b a).mpr ⟨hb, ha, hab⟩⟩,
     fun b hb a₁ ha₁ a₂ ha₂ h1 h2 ↦ hf.2.1 a₁ ha₁ a₂ ha₂ b hb
       ((hhas b a₁).mp h1).2.2 ((hhas b a₂).mp h2).2.2⟩,
    fun b₁ hb₁ b₂ hb₂ a ha h1 h2 ↦ hf.1.2.2 a ha b₁ hb₁ b₂ hb₂
      ((hhas b₁ a).mp h1).2.2 ((hhas b₂ a).mp h2).2.2,
    fun a ha ↦ let ⟨b, hb, hab⟩ := hf.1.2.1 a ha; ⟨b, hb, (hhas b a).mpr ⟨hb, ha, hab⟩⟩⟩,
    fun b a hb ha ↦ by rw [hhas b a]; exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hb, ha, h⟩⟩⟩

/-- Symmetry of equinumerosity in `M`. -/
theorem zf_bij_symm {A B : M} (h : EquinM A B) : EquinM B A := by
  rw [equinM_iff] at h ⊢
  obtain ⟨_, hf⟩ := h; obtain ⟨g, hg, _⟩ := zf_func_inv hf; exact ⟨g, hg⟩

/-- Composition of `FuncOnM` in `M`. -/
theorem zf_funcOn_comp {A B C f g : M} (hf : FuncOnM A B f) (hg : FuncOnM B C g) :
    ∃ h : M, FuncOnM A C h ∧ ∀ a c : M, RelMem a A → RelMem c C →
      (HasPairM h a c ↔ ∃ b : M, RelMem b B ∧ HasPairM f a b ∧ HasPairM g b c) := by
  rw [funcOnM_iff] at hf hg
  obtain ⟨P, hP⟩ := zf_prod A C; rw [prodM_iff] at hP
  let φ : Language.setTheory.BoundedFormula Empty 7 :=
    bdExMem (&0) (bdExMem (&2) (isKuratowskiPairFormula.substBound ![&7, &8, &6] ⊓
      bdExMem (&1) (hasPairFormula.substBound ![&3, &7, &9] ⊓
        hasPairFormula.substBound ![&4, &9, &8])))
  obtain ⟨h, hh⟩ := zf_sep (k := 5) φ ![A, B, C, f, g] P
  have hφ (z : M) : φ.Realize Empty.elim (Fin.snoc (Fin.snoc ![A, B, C, f, g] P) z) ↔
      ∃ a : M, RelMem a A ∧ ∃ c : M, RelMem c C ∧ PairM a c z ∧
        ∃ b : M, RelMem b B ∧ HasPairM f a b ∧ HasPairM g b c := by
    simp only [φ, realize_bdExMem, BoundedFormula.realize_inf, realize_subst3, fin_snoc5,
      fin_snoc6, fin_snoc7, fin_snoc8, fin_snoc9, realize_bvar_M, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, ← pairM_iff_realize, ← hasPairM_iff_realize,
      ← relMem_iff]
  have hhas (a c : M) : HasPairM h a c ↔ RelMem a A ∧ RelMem c C ∧
      ∃ b : M, RelMem b B ∧ HasPairM f a b ∧ HasPairM g b c := by
    rw [hasPairM_iff]
    refine ⟨fun ⟨p, hp, hac⟩ ↦ ?_, fun ⟨ha, hc, b, hb, hfb, hgb⟩ ↦ ?_⟩
    · obtain ⟨a', ha', c', hc', hp', b, hb, h1, h2⟩ := (hφ p).mp ((hh p).mp hp).2
      obtain ⟨rfl, rfl⟩ := zf_pair_inj hac hp'; exact ⟨ha', hc', b, hb, h1, h2⟩
    · obtain ⟨p, hp⟩ := zf_pair a c
      exact ⟨p, (hh p).mpr ⟨relMem_of_hasPair (hP.1 a ha c hc) hp,
        (hφ p).mpr ⟨a, ha, c, hc, hp, b, hb, hfb, hgb⟩⟩, hp⟩
  refine ⟨h, (funcOnM_iff _ _ _).mpr
    ⟨fun p hp ↦ let ⟨a, ha, c, hc, hac, _⟩ := (hφ p).mp ((hh p).mp hp).2; ⟨a, ha, c, hc, hac⟩,
      fun a ha ↦ let ⟨b, hb, hfb⟩ := hf.2.1 a ha; let ⟨c, hc, hgc⟩ := hg.2.1 b hb
        ⟨c, hc, (hhas a c).mpr ⟨ha, hc, b, hb, hfb, hgc⟩⟩,
      fun a ha c₁ hc₁ c₂ hc₂ h1 h2 ↦ by
        obtain ⟨_, _, b₁, hb₁, hf₁, hg₁⟩ := (hhas a c₁).mp h1
        obtain ⟨_, _, b₂, hb₂, hf₂, hg₂⟩ := (hhas a c₂).mp h2
        have hbEq := hf.2.2 a ha b₁ hb₁ b₂ hb₂ hf₁ hf₂
        exact hg.2.2 b₁ hb₁ c₁ hc₁ c₂ hc₂ hg₁ (hbEq ▸ hg₂)⟩,
    fun a c ha hc ↦ by rw [hhas a c]; exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨ha, hc, h⟩⟩⟩

/-- Composition of injections in `M`. -/
theorem zf_inj_comp {A B C f g : M} (hf : InjM A B f) (hg : InjM B C g) :
    ∃ h : M, InjM A C h ∧ ∀ a c : M, RelMem a A → RelMem c C →
      (HasPairM h a c ↔ ∃ b : M, RelMem b B ∧ HasPairM f a b ∧ HasPairM g b c) := by
  obtain ⟨h, hh, hhas⟩ := zf_funcOn_comp hf.1 hg.1
  refine ⟨h, ⟨hh, fun a₁ ha₁ a₂ ha₂ c hc h1 h2 ↦ ?_⟩, hhas⟩
  obtain ⟨b₁, hb₁, hf₁, hg₁⟩ := (hhas a₁ c ha₁ hc).mp h1
  obtain ⟨b₂, hb₂, hf₂, hg₂⟩ := (hhas a₂ c ha₂ hc).mp h2
  have hbEq := hg.2 b₁ hb₁ b₂ hb₂ c hc hg₁ hg₂
  exact hf.2 a₁ ha₁ a₂ ha₂ b₁ hb₁ hf₁ (hbEq ▸ hf₂)

/-- Composition of bijections in `M`. -/
theorem zf_func_comp {A B C f g : M} (hf : BijectionM A B f) (hg : BijectionM B C g) :
    ∃ h : M, BijectionM A C h ∧ ∀ a c : M, RelMem a A → RelMem c C →
      (HasPairM h a c ↔ ∃ b : M, RelMem b B ∧ HasPairM f a b ∧ HasPairM g b c) := by
  obtain ⟨h, hh, hhas⟩ := zf_inj_comp hf.injM hg.injM
  rw [bijectionM_iff] at hg hf
  refine ⟨h, (bijectionM_iff A C h).mpr ⟨hh.1, hh.2, fun c hc ↦ ?_⟩, hhas⟩
  obtain ⟨b, hb, hgb⟩ := hg.2.2 c hc; obtain ⟨a, ha, hfa⟩ := hf.2.2 b hb
  exact ⟨a, ha, (hhas a c ha hc).mpr ⟨b, hb, hfa, hgb⟩⟩

/-- Transitivity of equinumerosity in `M`. -/
theorem zf_bij_trans {A B C : M} (h₁ : EquinM A B) (h₂ : EquinM B C) : EquinM A C := by
  rw [equinM_iff] at h₁ h₂ ⊢
  obtain ⟨_, hf⟩ := h₁; obtain ⟨_, hg⟩ := h₂; obtain ⟨h, hh, _⟩ := zf_func_comp hf hg; exact ⟨h, hh⟩

end BasicBuilders

/-! ### 3. Internal `ω_M`, Natural Numbers, and Finite-Ordinal Induction -/

section OmegaAndInduction
variable {M : Type*} [Language.setTheory.Structure M] [hM : M ⊨ zfTheory]

omit hM in
private lemma zf_isOrdinal_trans {x : M} (hx : isOrdinalFormula.Realize Empty.elim ![x]) :
    ∀ y z : M, RelMem y x → RelMem z y → RelMem z x := by
  rw [isOrdinalFormula_def, BoundedFormula.realize_inf, BoundedFormula.realize_inf,
    realize_isTransitiveFormula_iff] at hx
  intro y z hyx hzy
  exact (relMem_iff z x).mpr (hx.1.1 y z ((relMem_iff y x).mp hyx) ((relMem_iff z y).mp hzy))

omit hM in
/-- Every element of a finite ordinal is a finite ordinal (`M` need not satisfy Foundation here). -/
theorem isFiniteOrdinal_mem {x y : M} (hx : IsFiniteOrdinalM x) (hy : RelMem y x) :
    IsFiniteOrdinalM y := by
  rw [isFiniteOrdinalM_def] at hx ⊢
  exact isFiniteOrdinal_of_mem hx ((relMem_iff y x).mp hy)

omit hM in
theorem isFiniteOrdinal_of_nat {n : ℕ} {nM : M} (hn : NatM n nM) : IsFiniteOrdinalM nM := by
  rw [isFiniteOrdinalM_def]
  induction n generalizing nM with
  | zero =>
    rw [natM_zero_iff, emptyM_iff] at hn
    exact isFiniteOrdinal_empty fun z h ↦ hn z ((relMem_iff z nM).mpr h)
  | succ n ih =>
    rw [natM_succ_iff] at hn
    obtain ⟨y, hy, hsucc⟩ := hn; rw [succM_iff] at hsucc
    exact isFiniteOrdinal_succ (ih hy) ((realize_isSuccFormula_iff y nM).mpr fun z ↦ by
      simpa only [← relMem_iff] using hsucc z)

theorem zf_omega_inductive_subset {I z : M} (hI : IsInductiveM I) (hz : IsFiniteOrdinalM z) :
    RelMem z I := by
  rw [isInductiveM_iff] at hI
  by_contra hnot
  obtain ⟨s, hs⟩ := zf_succ z; rw [succM_iff] at hs
  obtain ⟨S, hS⟩ := zf_sep (k := 1) (∼(memFormula (&2) (&0))) ![I] s
  have hS_iff (w : M) : RelMem w S ↔ RelMem w s ∧ ¬ RelMem w I := by
    simp only [hS w, BoundedFormula.realize_not, realize_memFormula, fin_snoc1, fin_snoc2,
      realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val, ← relMem_iff]
  obtain ⟨y, hyS, hmin⟩ := zf_foundation ⟨z, (hS_iff z).mpr ⟨(hs z).mpr (.inr rfl), hnot⟩⟩
  obtain ⟨hys, hyI⟩ := (hS_iff y).mp hyS
  have hyFin : IsFiniteOrdinalM y := ((hs y).mp hys).elim (isFiniteOrdinal_mem hz) (· ▸ hz)
  obtain ⟨_, hbase, _⟩ :=
    (realize_isFiniteOrdinalFormula_iff y).mp ((isFiniteOrdinalM_def y).mp hyFin)
  rcases hbase with hyEmpty | ⟨k, hky, hksucc⟩
  · obtain ⟨e, he, heI⟩ := hI.1
    have heEmpty : EmptyM e := (emptyM_iff e).mpr he
    have hyE : EmptyM y := (emptyM_iff y).mpr fun w hw ↦ hyEmpty w ((relMem_iff w y).mp hw)
    exact hyI ((zf_empty_uniq heEmpty hyE) ▸ heI)
  · rw [← relMem_iff] at hky
    have hks : RelMem k s := by
      rcases (hs y).mp hys with hyz | rfl
      · have hzOrd := zf_isOrdinal_trans
          ((realize_isFiniteOrdinalFormula_iff z).mp ((isFiniteOrdinalM_def z).mp hz)).1
        exact (hs k).mpr (.inl (hzOrd y k hyz hky))
      · exact (hs k).mpr (.inl hky)
    have hkI : RelMem k I := by
      by_contra hnk; exact hmin k hky ((hS_iff k).mpr ⟨hks, hnk⟩)
    obtain ⟨y', hy'succ, hy'I⟩ := hI.2 k hkI
    have hyEq : y' = y := zf_ext fun w ↦ by
      have h1 := hy'succ w; have h2 := ((realize_isSuccFormula_iff k y).mp hksucc) w
      simp only [← relMem_iff] at h1 h2; exact h1.trans h2.symm
    exact hyI (hyEq ▸ hy'I)

/-- Existence of the unique set `ω_M` of finite ordinals in any model of `zfTheory`. -/
theorem zf_omega_exists : ∃ ω : M, OmegaM ω := by
  obtain ⟨I, hI⟩ := zf_infinity (M := M)
  obtain ⟨ω, hω⟩ := zf_sep (k := 0) (isFiniteOrdinalFormula.substBound ![&1]) default I
  refine ⟨ω, (omegaM_iff ω).mpr fun z ↦ (hω z).trans ?_⟩
  simp only [realize_subst1, fin_snoc0, fin_snoc1, realize_bvar_M, ← isFiniteOrdinalM_def]
  exact ⟨And.right, fun hz ↦ ⟨zf_omega_inductive_subset hI hz, hz⟩⟩

/-- Uniqueness of `ω_M` in any model of `zfTheory`. -/
theorem zf_omega_uniq {ω₁ ω₂ : M} (h₁ : OmegaM ω₁) (h₂ : OmegaM ω₂) : ω₁ = ω₂ := by
  rw [omegaM_iff] at h₁ h₂
  exact zf_ext fun z ↦ (h₁ z).trans (h₂ z).symm

/-- Existence and uniqueness of internal natural numbers `NatM n` in any model of `zfTheory`. -/
theorem zf_nat_exists (n : ℕ) : ∃! x : M, NatM n x := by
  induction n with
  | zero =>
    obtain ⟨e, he⟩ := zf_empty (M := M)
    exact ⟨e, (natM_zero_iff e).mpr he, fun e' he' ↦ zf_empty_uniq ((natM_zero_iff e').mp he') he⟩
  | succ n ih =>
    obtain ⟨y, hy, hyu⟩ := ih; obtain ⟨s, hs⟩ := zf_succ y
    refine ⟨s, (natM_succ_iff n s).mpr ⟨y, hy, hs⟩, fun s' hs' ↦ ?_⟩
    obtain ⟨y', hy', hss'⟩ := (natM_succ_iff n s').mp hs'
    obtain rfl := hyu y' hy'
    rw [succM_iff] at hs hss'
    exact zf_ext fun z ↦ (hss' z).trans (hs z).symm

omit hM in
theorem natM_mem_omega {n : ℕ} {nM ω : M} (hn : NatM n nM) (hω : OmegaM ω) : RelMem nM ω :=
  ((omegaM_iff ω).mp hω nM).mpr (isFiniteOrdinal_of_nat hn)

/-- Full first-order `ω_M`-induction for arbitrary formulas `φ` in `M ⊨ zfTheory`. -/
theorem zf_omega_induction {k : ℕ} (φ : Language.setTheory.BoundedFormula Empty (k + 1))
    (p : Fin k → M)
    (hbase : ∀ e : M, EmptyM e → φ.Realize Empty.elim (Fin.snoc p e))
    (hstep : ∀ m s : M, IsFiniteOrdinalM m → SuccM m s →
      φ.Realize Empty.elim (Fin.snoc p m) → φ.Realize Empty.elim (Fin.snoc p s)) :
    ∀ m : M, IsFiniteOrdinalM m → φ.Realize Empty.elim (Fin.snoc p m) := by
  intro z hz; by_contra hnot
  obtain ⟨s, hs⟩ := zf_succ z; rw [succM_iff] at hs
  let ψ : Language.setTheory.BoundedFormula Empty (k + 2) :=
    ∼(φ.substBound (Fin.snoc (fun i : Fin k ↦ &(i.castSucc.castSucc)) (&(Fin.last (k + 1)))))
  obtain ⟨S, hS⟩ := zf_sep (k := k) ψ p s
  have hS_iff (w : M) : RelMem w S ↔ RelMem w s ∧ ¬ φ.Realize Empty.elim (Fin.snoc p w) := by
    refine (hS w).trans (and_congr_right fun _ ↦ ?_)
    simp only [ψ, BoundedFormula.realize_not, realize_substBound]
    exact not_congr <| iff_of_eq <| congrArg (φ.Realize Empty.elim) <| by
      ext i; exact Fin.lastCases (by simp) (fun j ↦ by simp) i
  obtain ⟨y, hyS, hmin⟩ := zf_foundation ⟨z, (hS_iff z).mpr ⟨(hs z).mpr (.inr rfl), hnot⟩⟩
  obtain ⟨hys, hyφ⟩ := (hS_iff y).mp hyS
  have hyFin : IsFiniteOrdinalM y := ((hs y).mp hys).elim (isFiniteOrdinal_mem hz) (· ▸ hz)
  obtain ⟨_, hbase', _⟩ :=
    (realize_isFiniteOrdinalFormula_iff y).mp ((isFiniteOrdinalM_def y).mp hyFin)
  rcases hbase' with hyEmpty | ⟨m, hmy, hmsucc⟩
  · exact hyφ (hbase y ((emptyM_iff y).mpr fun w hw ↦ hyEmpty w ((relMem_iff w y).mp hw)))
  · rw [← relMem_iff] at hmy
    have hms : RelMem m s := by
      rcases (hs y).mp hys with hyz | rfl
      · have hzOrd := zf_isOrdinal_trans
          ((realize_isFiniteOrdinalFormula_iff z).mp ((isFiniteOrdinalM_def z).mp hz)).1
        exact (hs m).mpr (.inl (hzOrd y m hyz hmy))
      · exact (hs m).mpr (.inl hmy)
    have hmφ : φ.Realize Empty.elim (Fin.snoc p m) := by
      by_contra hnm; exact hmin m hmy ((hS_iff m).mpr ⟨hms, hnm⟩)
    have hmSucc : SuccM m y := (succM_iff m y).mpr fun w ↦ by
      simpa only [← relMem_iff] using ((realize_isSuccFormula_iff m y).mp hmsucc) w
    exact hyφ (hstep m y (isFiniteOrdinal_mem hyFin hmy) hmSucc hmφ)

theorem zf_omega_empty_le {e k : M} (he : EmptyM e) (hk : IsFiniteOrdinalM k) :
    RelMem e k ∨ e = k := by
  let φ : Language.setTheory.BoundedFormula Empty 2 := memFormula (&0) (&1) ⊔ (&0 =' &1)
  have hφ (u v : M) : φ.Realize Empty.elim ![u, v] ↔ RelMem u v ∨ u = v := by
    simp only [φ, BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
      realize_memFormula, realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one, ← relMem_iff]
  refine (hφ e k).mp (by
    rw [← fin_snoc1]
    exact zf_omega_induction φ ![e]
      (fun e₀ he₀ ↦ by rw [fin_snoc1]; exact (hφ e e₀).mpr (.inr (zf_empty_uniq he he₀)))
      (fun m s _ hs ih ↦ by
        rw [fin_snoc1] at ih ⊢; rw [succM_iff] at hs
        exact (hφ e s).mpr (.inl ((hs e).mpr ((hφ e m).mp ih)))) k hk)

theorem zf_omega_succ_le_of_lt {m s k : M} (hs : SuccM m s) (hk : IsFiniteOrdinalM k)
    (hmk : RelMem m k) : RelMem s k ∨ s = k := by
  let φ : Language.setTheory.BoundedFormula Empty 3 :=
    memFormula (&0) (&2) ⟹ (memFormula (&1) (&2) ⊔ (&1 =' &2))
  have hφ (u v w : M) : φ.Realize Empty.elim ![u, v, w] ↔ RelMem u w → RelMem v w ∨ v = w := by
    simp only [φ, BoundedFormula.realize_imp, BoundedFormula.realize_sup,
      BoundedFormula.realize_bdEqual, realize_memFormula, realize_bvar_M, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, ← relMem_iff]
  refine (hφ m s k).mp (by
    rw [← fin_snoc2]
    exact zf_omega_induction φ ![m, s]
      (fun e he ↦ by
        rw [fin_snoc2]; rw [emptyM_iff] at he
        exact (hφ m s e).mpr fun h ↦ (he m h).elim)
      (fun a b _ hb ih ↦ by
        rw [fin_snoc2] at ih ⊢; rw [succM_iff] at hb hs
        exact (hφ m s b).mpr fun hmb ↦ by
          rcases (hb m).mp hmb with hma | rfl
          · exact .inl ((hb s).mpr ((hφ m s a).mp ih hma))
          · exact .inr (zf_ext fun z ↦ (hs z).trans (hb z).symm)) k hk) hmk

/-- Trichotomy on `ω_M` (`IsFiniteOrdinalM`) in any model of `zfTheory`. -/
theorem zf_omega_trichotomy {m k : M} (hm : IsFiniteOrdinalM m) (hk : IsFiniteOrdinalM k) :
    RelMem m k ∨ m = k ∨ RelMem k m := by
  let φ : Language.setTheory.BoundedFormula Empty 1 :=
    ∀' (isFiniteOrdinalFormula.substBound ![&1] ⟹
      (memFormula (&0) (&1) ⊔ (&0 =' &1) ⊔ memFormula (&1) (&0)))
  have hφ (u : M) : φ.Realize Empty.elim ![u] ↔
      ∀ v : M, IsFiniteOrdinalM v → RelMem u v ∨ u = v ∨ RelMem v u := by
    simp only [φ, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, realize_memFormula,
      realize_subst1, fin_snoc1, realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one,
      ← relMem_iff, ← isFiniteOrdinalM_def, or_assoc]
  have h0 := zf_omega_induction φ default
    (fun e he ↦ by
      rw [fin_snoc0]; exact (hφ e).mpr fun v hv ↦ (zf_omega_empty_le he hv).elim .inl (.inr ∘ .inl))
    (fun u s _ hs ih ↦ by
      rw [fin_snoc0] at ih ⊢
      refine (hφ s).mpr fun v hv ↦ ?_
      rw [succM_iff] at hs
      rcases (hφ u).mp ih v hv with huv | rfl | hvu
      · exact (zf_omega_succ_le_of_lt ((succM_iff u s).mpr hs) hv huv).elim .inl (.inr ∘ .inl)
      · exact .inr (.inr ((hs u).mpr (.inr rfl)))
      · exact .inr (.inr ((hs v).mpr (.inl hvu))))
    m hm
  rw [fin_snoc0] at h0
  exact (hφ m).mp h0 k hk

omit hM in
/-- Transitivity of membership inside a finite ordinal. -/
theorem zf_omega_trans {k y z : M} (hk : IsFiniteOrdinalM k) (hyk : RelMem y k) (hzy : RelMem z y) :
    RelMem z k := by
  rw [isFiniteOrdinalM_def] at hk
  exact zf_isOrdinal_trans ((realize_isFiniteOrdinalFormula_iff k).mp hk).1 y z hyk hzy

omit hM in
/-- Every successor of a finite ordinal is a finite ordinal. -/
theorem zf_omega_succ_fin {m s : M} (hm : IsFiniteOrdinalM m) (hs : SuccM m s) :
    IsFiniteOrdinalM s := by
  rw [isFiniteOrdinalM_def] at hm ⊢; rw [succM_iff] at hs
  exact isFiniteOrdinal_succ hm ((realize_isSuccFormula_iff m s).mpr fun z ↦ by
    simpa only [← relMem_iff] using hs z)

/-- Injectivity of `SuccM` in any model of `zfTheory`. -/
theorem zf_omega_succ_inj {m₁ m₂ s : M} (h₁ : SuccM m₁ s) (h₂ : SuccM m₂ s) : m₁ = m₂ := by
  rw [succM_iff] at h₁ h₂
  rcases (h₁ m₂).mp ((h₂ m₂).mpr (.inr rfl)) with h₂₁ | rfl
  · rcases (h₂ m₁).mp ((h₁ m₁).mpr (.inr rfl)) with h₁₂ | hEq
    · exact (zf_mem_asym h₂₁ h₁₂).elim
    · exact hEq
  · rfl

omit hM in
/-- Any nonempty finite ordinal is the successor of an element of itself. -/
theorem zf_omega_pred {n : M} (hn : IsFiniteOrdinalM n) (hne : ¬ EmptyM n) :
    ∃ m : M, IsFiniteOrdinalM m ∧ SuccM m n ∧ RelMem m n := by
  rw [isFiniteOrdinalM_def] at hn
  obtain ⟨_, hbase, _⟩ := (realize_isFiniteOrdinalFormula_iff n).mp hn
  rcases hbase with he | ⟨m, hmn, hsucc⟩
  · exact (hne ((emptyM_iff n).mpr fun w hw ↦ he w ((relMem_iff w n).mp hw))).elim
  · rw [← relMem_iff] at hmn
    exact ⟨m, isFiniteOrdinal_mem ((isFiniteOrdinalM_def n).mpr hn) hmn,
      (succM_iff m n).mpr fun z ↦ by
        simpa only [← relMem_iff] using ((realize_isSuccFormula_iff m n).mp hsucc) z, hmn⟩

/-- The empty set belongs to every nonempty finite ordinal. -/
theorem zf_omega_zero_mem {n e : M} (hn : IsFiniteOrdinalM n) (hne : ¬ EmptyM n) (he : EmptyM e) :
    RelMem e n :=
  (zf_omega_empty_le he hn).resolve_right (fun hEq ↦ hne (hEq ▸ he))

end OmegaAndInduction

/-! ### 4. Choice-Free Cantor–Bernstein Theorem in `zfTheory` -/

section CantorBernstein
variable {M : Type*} [Language.setTheory.Structure M] [hM : M ⊨ zfTheory]

/-- Choice-free Cantor–Bernstein theorem in any model of `zfTheory` via Knaster–Tarski. -/
theorem zf_cantor_bernstein {A B f g : M} (hf : InjM A B f) (hg : InjM B A g) : EquinM A B := by
  have hfF := (funcOnM_iff A B f).mp hf.1
  have hgF := (funcOnM_iff B A g).mp hg.1
  obtain ⟨PA, hPA⟩ := zf_powerset A; rw [powersetM_iff] at hPA
  let φF : Language.setTheory.BoundedFormula Empty 6 :=
    bdAllMem (&0) ((∼(bdExMem (&1) (hasPairFormula.substBound ![&3, &7, &6] ⊓
      ∼(bdExMem (&5) (hasPairFormula.substBound ![&2, &8, &7]))))) ⟹ memFormula (&6) (&5))
  obtain ⟨ℱ, hℱ⟩ := zf_sep (k := 4) φF ![A, B, f, g] PA
  have hℱ_iff (S : M) : RelMem S ℱ ↔ SubsetM S A ∧
      ∀ a' : M, RelMem a' A → (¬ ∃ b : M, RelMem b B ∧ HasPairM g b a' ∧
        ¬ ∃ a : M, RelMem a S ∧ HasPairM f a b) → RelMem a' S := by
    refine (hℱ S).trans (and_congr ((hPA S).trans (subsetM_iff S A).symm) ?_)
    simp only [φF, BoundedFormula.realize_imp, BoundedFormula.realize_not, realize_bdAllMem,
      realize_bdExMem, BoundedFormula.realize_inf, realize_memFormula, realize_subst3, fin_snoc4,
      fin_snoc5, fin_snoc6, fin_snoc7, fin_snoc8, realize_bvar_M, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, ← hasPairM_iff_realize, ← relMem_iff]
  let φC : Language.setTheory.BoundedFormula Empty 3 := bdAllMem (&0) (memFormula (&2) (&3))
  obtain ⟨C, hC⟩ := zf_sep (k := 1) φC ![ℱ] A
  have hC_iff (a : M) : RelMem a C ↔ RelMem a A ∧ ∀ S : M, RelMem S ℱ → RelMem a S := by
    refine (hC a).trans (and_congr_right fun _ ↦ ?_)
    simp only [φC, realize_bdAllMem, realize_memFormula, fin_snoc1, fin_snoc2, fin_snoc3,
      realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val, ← relMem_iff]
  have hA_mem : RelMem A ℱ :=
    (hℱ_iff A).mpr ⟨(subsetM_iff _ _).mpr fun _ h ↦ h, fun a' ha' _ ↦ ha'⟩
  have hC_sub_S {S : M} (hS : RelMem S ℱ) : SubsetM C S :=
    (subsetM_iff _ _).mpr fun a ha ↦ ((hC_iff a).mp ha).2 S hS
  have hC_sub_A : SubsetM C A := (subsetM_iff _ _).mpr fun a ha ↦ ((hC_iff a).mp ha).1
  let ψ : Language.setTheory.BoundedFormula Empty 6 :=
    ∼(bdExMem (&1) (hasPairFormula.substBound ![&3, &6, &5] ⊓
      ∼(bdExMem (&0) (hasPairFormula.substBound ![&2, &7, &6]))))
  obtain ⟨ΦC, hΦC⟩ := zf_sep (k := 4) ψ ![C, B, f, g] A
  have hΦC_iff (a' : M) : RelMem a' ΦC ↔ RelMem a' A ∧
      ¬ ∃ b : M, RelMem b B ∧ HasPairM g b a' ∧ ¬ ∃ a : M, RelMem a C ∧ HasPairM f a b := by
    refine (hΦC a').trans (and_congr_right fun _ ↦ ?_)
    simp only [ψ, BoundedFormula.realize_not, realize_bdExMem, BoundedFormula.realize_inf,
      realize_subst3, fin_snoc4, fin_snoc5, fin_snoc6, fin_snoc7, realize_bvar_M,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← hasPairM_iff_realize,
      ← relMem_iff]
  have hΦC_sub_C : SubsetM ΦC C := (subsetM_iff _ _).mpr fun a ha ↦
    (hC_iff a).mpr ⟨((hΦC_iff a).mp ha).1, fun S hS ↦ ((hℱ_iff S).mp hS).2 a
      ((hΦC_iff a).mp ha).1 fun ⟨b, hb, hgb, hno⟩ ↦ ((hΦC_iff a).mp ha).2
        ⟨b, hb, hgb, fun ⟨x, hxC, hfx⟩ ↦ hno ⟨x, (subsetM_iff _ _).mp (hC_sub_S hS) x hxC, hfx⟩⟩⟩
  have hΦC_mem : RelMem ΦC ℱ := (hℱ_iff ΦC).mpr ⟨(subsetM_iff _ _).mpr fun a ha ↦
      (subsetM_iff _ _).mp hC_sub_A a ((subsetM_iff _ _).mp hΦC_sub_C a ha),
    fun a' ha' hcond ↦ (hΦC_iff a').mpr ⟨ha', fun ⟨b, hb, hgb, hno⟩ ↦ hcond
      ⟨b, hb, hgb, fun ⟨x, hxΦ, hfx⟩ ↦ hno ⟨x, (subsetM_iff _ _).mp hΦC_sub_C x hxΦ, hfx⟩⟩⟩⟩
  have hC_iff_Φ (a' : M) (ha' : RelMem a' A) : RelMem a' C ↔
      ¬ ∃ b : M, RelMem b B ∧ HasPairM g b a' ∧ ¬ ∃ a : M, RelMem a C ∧ HasPairM f a b :=
    ⟨fun haC ↦ ((hΦC_iff a').mp ((subsetM_iff _ _).mp (hC_sub_S hΦC_mem) a' haC)).2,
      fun h ↦ (subsetM_iff _ _).mp hΦC_sub_C a' ((hΦC_iff a').mpr ⟨ha', h⟩)⟩
  obtain ⟨P, hP⟩ := zf_prod A B; rw [prodM_iff] at hP
  let φh : Language.setTheory.BoundedFormula Empty 7 :=
    bdExMem (&0) (bdExMem (&1) (isKuratowskiPairFormula.substBound ![&7, &8, &6] ⊓
      ((memFormula (&7) (&2) ⊓ hasPairFormula.substBound ![&3, &7, &8]) ⊔
       (∼(memFormula (&7) (&2)) ⊓ hasPairFormula.substBound ![&4, &8, &7]))))
  obtain ⟨h, hh⟩ := zf_sep (k := 5) φh ![A, B, C, f, g] P
  have hφh (z : M) : φh.Realize Empty.elim (Fin.snoc (Fin.snoc ![A, B, C, f, g] P) z) ↔
      ∃ a : M, RelMem a A ∧ ∃ b : M, RelMem b B ∧ PairM a b z ∧
        ((RelMem a C ∧ HasPairM f a b) ∨ (¬ RelMem a C ∧ HasPairM g b a)) := by
    simp only [φh, realize_bdExMem, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
      BoundedFormula.realize_not, realize_memFormula, realize_subst3, fin_snoc5, fin_snoc6,
      fin_snoc7, fin_snoc8, realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, ← pairM_iff_realize, ← hasPairM_iff_realize, ← relMem_iff]
  have hhas (a b : M) : HasPairM h a b ↔ RelMem a A ∧ RelMem b B ∧
      ((RelMem a C ∧ HasPairM f a b) ∨ (¬ RelMem a C ∧ HasPairM g b a)) := by
    rw [hasPairM_iff]
    refine ⟨fun ⟨p, hp, hab⟩ ↦ ?_, fun ⟨ha, hb, hor⟩ ↦ ?_⟩
    · obtain ⟨a', ha', b', hb', hp', hor⟩ := (hφh p).mp ((hh p).mp hp).2
      obtain ⟨rfl, rfl⟩ := zf_pair_inj hab hp'; exact ⟨ha', hb', hor⟩
    · obtain ⟨p, hp⟩ := zf_pair a b
      exact ⟨p, (hh p).mpr ⟨relMem_of_hasPair (hP.1 a ha b hb) hp,
        (hφh p).mpr ⟨a, ha, b, hb, hp, hor⟩⟩, hp⟩
  refine (equinM_iff _ _).mpr ⟨h, (bijectionM_iff _ _ _).mpr ⟨(funcOnM_iff _ _ _).mpr
    ⟨fun p hp ↦ let ⟨a, ha, b, hb, hba, _⟩ := (hφh p).mp ((hh p).mp hp).2; ⟨a, ha, b, hb, hba⟩,
      fun a ha ↦ by
        by_cases haC : RelMem a C
        · obtain ⟨b, hb, hfb⟩ := hfF.2.1 a ha
          exact ⟨b, hb, (hhas a b).mpr ⟨ha, hb, .inl ⟨haC, hfb⟩⟩⟩
        · have hex : ∃ b : M, RelMem b B ∧ HasPairM g b a ∧
              ¬ ∃ x : M, RelMem x C ∧ HasPairM f x b := by
            by_contra hno; exact haC ((hC_iff_Φ a ha).mpr hno)
          obtain ⟨b, hb, hgb, _⟩ := hex
          exact ⟨b, hb, (hhas a b).mpr ⟨ha, hb, .inr ⟨haC, hgb⟩⟩⟩,
      fun a ha b₁ hb₁ b₂ hb₂ h1 h2 ↦ by
        rcases ((hhas a b₁).mp h1).2.2 with ⟨haC, hf1⟩ | ⟨haC, hg1⟩ <;>
          rcases ((hhas a b₂).mp h2).2.2 with ⟨haC', hf2⟩ | ⟨haC', hg2⟩
        · exact hfF.2.2 a ha b₁ hb₁ b₂ hb₂ hf1 hf2
        · exact (haC' haC).elim
        · exact (haC haC').elim
        · exact hg.2 b₁ hb₁ b₂ hb₂ a ha hg1 hg2⟩,
    fun a₁ ha₁ a₂ ha₂ b hb h1 h2 ↦ by
      rcases ((hhas a₁ b).mp h1).2.2 with ⟨hC1, hf1⟩ | ⟨hC1, hg1⟩ <;>
        rcases ((hhas a₂ b).mp h2).2.2 with ⟨hC2, hf2⟩ | ⟨hC2, hg2⟩
      · exact hf.2 a₁ ha₁ a₂ ha₂ b hb hf1 hf2
      · have hex : ∃ b' : M, RelMem b' B ∧ HasPairM g b' a₂ ∧
            ¬ ∃ a : M, RelMem a C ∧ HasPairM f a b' := by
          by_contra hno; exact hC2 ((hC_iff_Φ a₂ ha₂).mpr hno)
        obtain ⟨b', hb', hgb', hno'⟩ := hex
        have hbEq : b = b' := hg.2 b hb b' hb' a₂ ha₂ hg2 hgb'
        exact (hno' ⟨a₁, hC1, hbEq ▸ hf1⟩).elim
      · have hex : ∃ b' : M, RelMem b' B ∧ HasPairM g b' a₁ ∧
            ¬ ∃ a : M, RelMem a C ∧ HasPairM f a b' := by
          by_contra hno; exact hC1 ((hC_iff_Φ a₁ ha₁).mpr hno)
        obtain ⟨b', hb', hgb', hno'⟩ := hex
        have hbEq : b = b' := hg.2 b hb b' hb' a₁ ha₁ hg1 hgb'
        exact (hno' ⟨a₂, hC2, hbEq ▸ hf2⟩).elim
      · exact hgF.2.2 b hb a₁ ha₁ a₂ ha₂ hg1 hg2,
    fun b hb ↦ by
      by_cases hex : ∃ a : M, RelMem a C ∧ HasPairM f a b
      · obtain ⟨a, haC, hfa⟩ := hex
        have haA := (subsetM_iff _ _).mp hC_sub_A a haC
        exact ⟨a, haA, (hhas a b).mpr ⟨haA, hb, .inl ⟨haC, hfa⟩⟩⟩
      · obtain ⟨a, ha, hga⟩ := hgF.2.1 b hb
        have haC : ¬ RelMem a C := fun haC ↦ (hC_iff_Φ a ha).mp haC ⟨b, hb, hga, hex⟩
        exact ⟨a, ha, (hhas a b).mpr ⟨ha, hb, .inr ⟨haC, hga⟩⟩⟩⟩⟩

end CantorBernstein

/-! ### 5. Choice-Free Finite-Ordinal Recursion in `zfTheory` -/

section OmegaRecursion
variable {M : Type*} [Language.setTheory.Structure M] [hM : M ⊨ zfTheory]

private def isApproxFormula (k N : ℕ)
    (step : Language.setTheory.BoundedFormula Empty (k + 3)) (iD ie₀ id₀ im is : Fin N) :
    Language.setTheory.BoundedFormula Empty (k + N) :=
  let n0 : Fin (N + 1) := Fin.last N
  let j : Fin (N + 1) := Fin.last N
  let js : Fin (N + 2) := Fin.last (N + 1)
  let dj : Fin (N + 3) := Fin.last (N + 2)
  let djs : Fin (N + 4) := Fin.last (N + 3)
  ∃' (isSuccFormula.substBound ![&(Fin.natAdd k im.castSucc), &(Fin.natAdd k n0)] ⊓
      isFuncOnFormula.substBound
        ![&(Fin.natAdd k n0), &(Fin.natAdd k iD.castSucc), &(Fin.natAdd k is.castSucc)]) ⊓
  hasPairFormula.substBound
    ![&(Fin.natAdd k is), &(Fin.natAdd k ie₀), &(Fin.natAdd k id₀)] ⊓
  bdAllMem (&(Fin.natAdd k im)) (∀' (isSuccFormula.substBound
      ![&(Fin.natAdd k j.castSucc), &(Fin.natAdd k js)] ⟹
    bdAllMem (&(Fin.natAdd k (iD.castAdd 2))) (bdAllMem (&(Fin.natAdd k (iD.castAdd 3)))
      ((hasPairFormula.substBound ![&(Fin.natAdd k (is.castAdd 4)),
          &(Fin.natAdd k (j.castAdd 3)), &(Fin.natAdd k dj.castSucc)] ⊓
        hasPairFormula.substBound ![&(Fin.natAdd k (is.castAdd 4)),
          &(Fin.natAdd k (js.castAdd 2)), &(Fin.natAdd k djs)]) ⟹
       substStep (k := k) (N := N + 4) step (&(Fin.natAdd k (j.castAdd 3)))
         (&(Fin.natAdd k dj.castSucc)) (&(Fin.natAdd k djs))))))

private def IsApproxM {k : ℕ} (step : Language.setTheory.BoundedFormula Empty (k + 3))
    (p : Fin k → M) (D e₀ d₀ m s : M) : Prop :=
  (∃ ms : M, SuccM m ms ∧ FuncOnM ms D s) ∧
  HasPairM s e₀ d₀ ∧
  ∀ j : M, RelMem j m → ∀ js : M, SuccM j js →
    ∀ dj : M, RelMem dj D → ∀ djs : M, RelMem djs D →
      HasPairM s j dj → HasPairM s js djs →
      step.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc p j) dj) djs)

omit hM in
private lemma realize_isApproxFormula {k N : ℕ}
    (step : Language.setTheory.BoundedFormula Empty (k + 3)) (iD ie₀ id₀ im is : Fin N)
    (p : Fin k → M) (vs : Fin N → M) :
    (isApproxFormula k N step iD ie₀ id₀ im is).Realize Empty.elim (Fin.append p vs) ↔
      IsApproxM step p (vs iD) (vs ie₀) (vs id₀) (vs im) (vs is) := by
  simp only [isApproxFormula, IsApproxM, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_bdAllMem, and_assoc, and_imp]
  refine and_congr (exists_congr fun ms ↦ ?_) (and_congr ?_ ?_)
  · rw [fin_snoc_append, realize_subst2, realize_subst3]
    simp only [realize_bvar_M, Fin.append_right, Fin.snoc_castSucc, Fin.snoc_last,
      realize_isSuccFormula_iff, realize_isFuncOnFormula_iff, succM_iff, ← relMem_iff]
  · rw [realize_subst3]
    simp only [realize_bvar_M, Fin.append_right, ← hasPairM_iff_realize]
  · refine forall_congr' fun j ↦ imp_congr
        (by simp only [realize_bvar_M, Fin.append_right, ← relMem_iff]) <|
      forall_congr' fun js ↦ imp_congr ?_ ?_
    · rw [fin_snoc_append, fin_snoc_append, realize_subst2]
      simp only [realize_bvar_M, Fin.append_right, Fin.snoc_castSucc, Fin.snoc_last,
        realize_isSuccFormula_iff, succM_iff, ← relMem_iff]
    · simp only [fin_snoc_append]
      have hi2 : (Fin.snoc (Fin.snoc vs j) js : Fin (N + 2) → M) (iD.castAdd 2) = vs iD := by
        have h : iD.castAdd 2 = iD.castSucc.castSucc := Fin.ext rfl
        rw [h]; simp only [Fin.snoc_castSucc]
      refine forall_congr' fun dj ↦ imp_congr
          (by simp only [realize_bvar_M, Fin.append_right, hi2, ← relMem_iff]) <|
        forall_congr' fun djs ↦ imp_congr ?_ ?_
      · have hi3' : (Fin.snoc (Fin.snoc (Fin.snoc vs j) js) dj : Fin (N + 3) → M)
            (iD.castAdd 3) = vs iD := by
          have h : iD.castAdd 3 = iD.castSucc.castSucc.castSucc := Fin.ext rfl
          rw [h]; simp only [Fin.snoc_castSucc]
        simp only [realize_bvar_M, Fin.append_right, hi3', ← relMem_iff]
      · have hc4 (idx : Fin N) :
            (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc vs j) js) dj) djs : Fin (N + 4) → M)
              (idx.castAdd 4) = vs idx := by
          have h : idx.castAdd 4 = idx.castSucc.castSucc.castSucc.castSucc := Fin.ext rfl
          rw [h]; simp only [Fin.snoc_castSucc]
        have hj3 :
            (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc vs j) js) dj) djs : Fin (N + 4) → M)
              ((Fin.last N).castAdd 3) = j := by
          have h : (Fin.last N).castAdd 3 = (Fin.last N).castSucc.castSucc.castSucc := Fin.ext rfl
          rw [h]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
        have hjs2 :
            (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc vs j) js) dj) djs : Fin (N + 4) → M)
              ((Fin.last (N + 1)).castAdd 2) = js := by
          have h :
              (Fin.last (N + 1)).castAdd 2 = (Fin.last (N + 1)).castSucc.castSucc := Fin.ext rfl
          rw [h]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
        have hdj1 :
            (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc vs j) js) dj) djs : Fin (N + 4) → M)
              (Fin.last (N + 2)).castSucc = dj := by
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
        have hdjs0 :
            (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc vs j) js) dj) djs : Fin (N + 4) → M)
              (Fin.last (N + 3)) = djs := by
          simp only [Fin.snoc_last]
        refine imp_congr ?_ (imp_congr ?_ ?_)
        · rw [realize_subst3]
          simp only [realize_bvar_M, Fin.append_right, hc4, hj3, hdj1, ← hasPairM_iff_realize]
        · rw [realize_subst3]
          simp only [realize_bvar_M, Fin.append_right, hc4, hjs2, hdjs0, ← hasPairM_iff_realize]
        · rw [realize_substStep (k := k) (N := N + 4) step _ _ _ p _
            (fun i ↦ by simp [Fin.append_left])]
          simp only [realize_bvar_M, Fin.append_right, hj3, hdj1, hdjs0]

/-- Choice-free primitive recursion over `ω_M` in any model of `zfTheory`. -/
theorem zf_omega_rec {k : ℕ} (step : Language.setTheory.BoundedFormula Empty (k + 3))
    (p : Fin k → M) {ω D d₀ : M} (hω : OmegaM ω) (hd₀ : RelMem d₀ D)
    (hstep : ∀ m d : M, IsFiniteOrdinalM m → RelMem d D →
      ∃! d' : M, RelMem d' D ∧
        step.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc p m) d) d')) :
    ∃ F : M, FuncOnM ω D F ∧ (∀ e : M, EmptyM e → HasPairM F e d₀) ∧
      ∀ m s d d' : M, IsFiniteOrdinalM m → SuccM m s → RelMem d D → RelMem d' D →
        HasPairM F m d →
        step.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc p m) d) d') → HasPairM F s d' := by
  have hω' := (omegaM_iff ω).mp hω
  obtain ⟨e₀, he₀⟩ := zf_empty (M := M)
  obtain ⟨P, hP⟩ := zf_prod ω D; have hP' := (prodM_iff ω D P).mp hP
  obtain ⟨𝒫P, h𝒫P⟩ := zf_powerset P; rw [powersetM_iff] at h𝒫P
  have hasApprox_uniq {m s₁ s₂ : M} (hm : IsFiniteOrdinalM m)
      (h₁ : IsApproxM step p D e₀ d₀ m s₁) (h₂ : IsApproxM step p D e₀ d₀ m s₂) : s₁ = s₂ := by
    obtain ⟨ms₁, hms₁, hs₁⟩ := h₁.1
    obtain ⟨ms₂, hms₂, hs₂⟩ := h₂.1
    have hms₁' := (succM_iff m ms₁).mp hms₁
    have hms₂' := (succM_iff m ms₂).mp hms₂
    have hmsEq : ms₁ = ms₂ := zf_ext fun z ↦ (hms₁' z).trans (hms₂' z).symm
    have hs₁' := (funcOnM_iff ms₁ D s₁).mp hs₁
    have hs₂' := (funcOnM_iff ms₁ D s₂).mp (hmsEq ▸ hs₂)
    let φA : Language.setTheory.BoundedFormula Empty 5 :=
      memFormula (&4) (&0) ⟹ bdAllMem (&1) (bdAllMem (&1)
        ((hasPairFormula.substBound ![&2, &4, &5] ⊓ hasPairFormula.substBound ![&3, &4, &6]) ⟹
          (&5 =' &6)))
    have hφA (j : M) : φA.Realize Empty.elim ![ms₁, D, s₁, s₂, j] ↔ RelMem j ms₁ →
        ∀ d₁ : M, RelMem d₁ D → ∀ d₂ : M, RelMem d₂ D →
          HasPairM s₁ j d₁ → HasPairM s₂ j d₂ → d₁ = d₂ := by
      simp only [φA, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
        BoundedFormula.realize_bdEqual, realize_bdAllMem, realize_memFormula, realize_subst3,
        fin_snoc5, fin_snoc6, realize_bvar_M, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, ← hasPairM_iff_realize, ← relMem_iff, and_imp]
    have hagree : ∀ j : M, IsFiniteOrdinalM j → RelMem j ms₁ →
        ∀ d₁ : M, RelMem d₁ D → ∀ d₂ : M, RelMem d₂ D →
          HasPairM s₁ j d₁ → HasPairM s₂ j d₂ → d₁ = d₂ := by
      intro j hj
      refine (hφA j).mp (by
        rw [← fin_snoc4]
        exact zf_omega_induction φA ![ms₁, D, s₁, s₂]
          (fun e he ↦ by
            rw [fin_snoc4]
            exact (hφA e).mpr fun _ d₁ hd₁ d₂ hd₂ h1 h2 ↦ by
              have heEq : e = e₀ := zf_empty_uniq he he₀
              have he_ms : RelMem e ms₁ := heEq ▸ (hms₁' e₀).mpr (zf_omega_empty_le he₀ hm)
              exact (hs₁'.2.2 e he_ms d₁ hd₁ d₀ hd₀ h1 (heEq ▸ h₁.2.1)).trans
                (hs₂'.2.2 e he_ms d₂ hd₂ d₀ hd₀ h2 (heEq ▸ h₂.2.1)).symm)
          (fun a b ha hab ih ↦ by
            rw [fin_snoc4] at ih ⊢
            have hab' := (succM_iff a b).mp hab
            exact (hφA b).mpr fun hbms d₁ hd₁ d₂ hd₂ h1 h2 ↦ by
              have ham : RelMem a m := by
                rcases (hms₁' b).mp hbms with hbm | rfl
                · exact zf_omega_trans hm hbm ((hab' a).mpr (.inr rfl))
                · exact (hab' a).mpr (.inr rfl)
              have hams : RelMem a ms₁ := (hms₁' a).mpr (.inl ham)
              obtain ⟨da₁, hda₁D, hda₁⟩ := hs₁'.2.1 a hams
              obtain ⟨da₂, hda₂D, hda₂⟩ := hs₂'.2.1 a hams
              have hda : da₁ = da₂ := (hφA a).mp ih hams da₁ hda₁D da₂ hda₂D hda₁ hda₂
              subst hda
              have hst1 := h₁.2.2 a ham b hab da₁ hda₁D d₁ hd₁ hda₁ h1
              have hst2 := h₂.2.2 a ham b hab da₁ hda₁D d₂ hd₂ hda₂ h2
              obtain ⟨d', ⟨_, _⟩, huniq⟩ := hstep a da₁ ha hda₁D
              exact (huniq d₁ ⟨hd₁, hst1⟩).trans (huniq d₂ ⟨hd₂, hst2⟩).symm)
          j hj)
    refine zf_ext fun p ↦ ⟨fun hp1 ↦ ?_, fun hp2 ↦ ?_⟩
    · obtain ⟨j, hj, d₁, hd₁, hpj⟩ := hs₁'.1 p hp1
      have hjFin : IsFiniteOrdinalM j := by
        rcases (hms₁' j).mp hj with hjm | rfl
        exacts [isFiniteOrdinal_mem hm hjm, hm]
      obtain ⟨d₂, hd₂, hpd₂⟩ := hs₂'.2.1 j hj
      have hdEq := hagree j hjFin hj d₁ hd₁ d₂ hd₂ ((hasPairM_iff _ _ _).mpr ⟨p, hp1, hpj⟩) hpd₂
      exact relMem_of_hasPair (hdEq ▸ hpd₂) hpj
    · obtain ⟨j, hj, d₂, hd₂, hpj⟩ := hs₂'.1 p hp2
      have hjFin : IsFiniteOrdinalM j := by
        rcases (hms₁' j).mp hj with hjm | rfl
        exacts [isFiniteOrdinal_mem hm hjm, hm]
      obtain ⟨d₁, hd₁, hpd₁⟩ := hs₁'.2.1 j hj
      have hdEq := hagree j hjFin hj d₁ hd₁ d₂ hd₂ hpd₁ ((hasPairM_iff _ _ _).mpr ⟨p, hp2, hpj⟩)
      exact relMem_of_hasPair (hdEq.symm ▸ hpd₁) hpj
  have hasApprox_step {a b s : M} (ha : IsFiniteOrdinalM a) (hab : SuccM a b)
      (hs𝒫 : RelMem s 𝒫P) (hsApprox : IsApproxM step p D e₀ d₀ a s) :
      ∃ s' : M, RelMem s' 𝒫P ∧ IsApproxM step p D e₀ d₀ b s' ∧
        ∀ d d' : M, RelMem d D → RelMem d' D → HasPairM s a d →
          step.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc p a) d) d') →
          HasPairM s' b d' := by
    have hab' := (succM_iff a b).mp hab
    obtain ⟨ms, hms, hfunc⟩ := hsApprox.1
    have hms' := (succM_iff a ms).mp hms
    have hmsEq : ms = b := zf_ext fun z ↦ (hms' z).trans (hab' z).symm
    have hfunc_b : FuncOnM b D s := hmsEq ▸ hfunc
    have hfunc'₀ := (funcOnM_iff b D s).mp hfunc_b
    obtain ⟨da, hdaD, hda⟩ := hfunc'₀.2.1 a ((hab' a).mpr (.inr rfl))
    obtain ⟨d', ⟨hd'D, hd'step⟩, hd'uniq⟩ := hstep a da ha hdaD
    obtain ⟨mss, hmss⟩ := zf_succ b; have hmss' := (succM_iff b mss).mp hmss
    obtain ⟨p', hp'⟩ := zf_pair b d'
    obtain ⟨sp, hsp⟩ := zf_sing p'; have hsp' := (singM_iff p' sp).mp hsp
    obtain ⟨s', hs'⟩ := zf_binUnion s sp; have hs'' := (binUnionM_iff s sp s').mp hs'
    have hbω : RelMem b ω := (hω' b).mpr (zf_omega_succ_fin ha hab)
    have hs'𝒫 : RelMem s' 𝒫P := (h𝒫P s').mpr fun z hz ↦ by
      rcases (hs'' z).mp hz with hzs | hzp
      · exact (h𝒫P s).mp hs𝒫 z hzs
      · rw [(hsp' z).mp hzp]; exact relMem_of_hasPair (hP'.1 b hbω d' hd'D) hp'
    have hhas' (x y : M) : HasPairM s' x y ↔ HasPairM s x y ∨ (x = b ∧ y = d') := by
      rw [hasPairM_iff, hasPairM_iff]
      refine ⟨fun ⟨q, hq, hxy⟩ ↦ ?_, fun h ↦ h.elim
        (fun ⟨q, hq, hxy⟩ ↦ ⟨q, (hs'' q).mpr (.inl hq), hxy⟩)
        (fun ⟨rfl, rfl⟩ ↦ ⟨p', (hs'' p').mpr (.inr ((hsp' p').mpr rfl)), hp'⟩)⟩
      rcases (hs'' q).mp hq with hqs | hqp
      · exact .inl ⟨q, hqs, hxy⟩
      · rw [(hsp' q).mp hqp] at hxy; exact .inr (zf_pair_inj hxy hp')
    have hfunc' : FuncOnM mss D s' := (funcOnM_iff mss D s').mpr
      ⟨fun q hq ↦ by
        rcases (hs'' q).mp hq with hqs | hqp
        · obtain ⟨x, hx, y, hy, hxy⟩ := hfunc'₀.1 q hqs
          exact ⟨x, (hmss' x).mpr (.inl hx), y, hy, hxy⟩
        · rw [(hsp' q).mp hqp]; exact ⟨b, (hmss' b).mpr (.inr rfl), d', hd'D, hp'⟩,
      fun x hx ↦ by
        rcases (hmss' x).mp hx with hxb | hxEqB
        · obtain ⟨y, hy, hxy⟩ := hfunc'₀.2.1 x hxb
          exact ⟨y, hy, (hhas' x y).mpr (.inl hxy)⟩
        · exact ⟨d', hd'D, (hhas' x d').mpr (.inr ⟨hxEqB, rfl⟩)⟩,
      fun x hx y₁ hy₁ y₂ hy₂ h1 h2 ↦ by
        rcases (hhas' x y₁).mp h1 with h1s | ⟨hxEq1, hyEq1⟩ <;>
          rcases (hhas' x y₂).mp h2 with h2s | ⟨hxEq2, hyEq2⟩
        · have hxb : RelMem x b := by
            rcases (hmss' x).mp hx with h | hxEqB
            · exact h
            · obtain ⟨q, hq, hbq⟩ := (hasPairM_iff _ _ _).mp h1s
              obtain ⟨x', hx', _, _, hxq⟩ := hfunc'₀.1 q hq
              exact (zf_pair_inj hbq hxq).1 ▸ hx'
          exact hfunc'₀.2.2 x hxb y₁ hy₁ y₂ hy₂ h1s h2s
        · obtain ⟨q, hq, hbq⟩ := (hasPairM_iff _ _ _).mp h1s
          obtain ⟨x', hx', _, _, hxq⟩ := hfunc'₀.1 q hq
          rw [← (zf_pair_inj hbq hxq).1, hxEq2] at hx'
          exact (zf_mem_irrefl b hx').elim
        · obtain ⟨q, hq, hbq⟩ := (hasPairM_iff _ _ _).mp h2s
          obtain ⟨x', hx', _, _, hxq⟩ := hfunc'₀.1 q hq
          rw [← (zf_pair_inj hbq hxq).1, hxEq1] at hx'
          exact (zf_mem_irrefl b hx').elim
        · exact hyEq1.trans hyEq2.symm⟩
    refine ⟨s', hs'𝒫, ⟨⟨mss, hmss, hfunc'⟩, (hhas' e₀ d₀).mpr (.inl hsApprox.2.1),
      fun j hjb js hjs dj hdj djs hdjs hj1 hj2 ↦ ?_⟩, fun d d'' hd hd'' hsd hst ↦ ?_⟩
    · rcases (hab' j).mp hjb with hja | hjEq
      · have hjsLe : RelMem js a ∨ js = a := zf_omega_succ_le_of_lt hjs ha hja
        have hjNeB : j ≠ b := fun hEq ↦ zf_mem_irrefl j (hEq ▸ hjb)
        have hjsNeB : js ≠ b := by
          rcases hjsLe with hlt | hEqA
          · exact fun hEq ↦ zf_mem_irrefl js (hEq ▸ ((hab' js).mpr (.inl hlt)))
          · exact hEqA ▸ fun hEq ↦ zf_mem_irrefl a (hEq ▸ ((hab' a).mpr (.inr rfl)))
        exact hsApprox.2.2 j hja js hjs dj hdj djs hdjs
          (((hhas' j dj).mp hj1).resolve_right (fun h ↦ hjNeB h.1))
          (((hhas' js djs).mp hj2).resolve_right (fun h ↦ hjsNeB h.1))
      · rw [hjEq] at hjs hj1
        have hjs' := (succM_iff a js).mp hjs
        have hjsEq : js = b := zf_ext fun z ↦ (hjs' z).trans (hab' z).symm
        have haNeB : a ≠ b := fun hEq ↦ zf_mem_irrefl a (hEq ▸ ((hab' a).mpr (.inr rfl)))
        have hj1s : HasPairM s a dj := ((hhas' a dj).mp hj1).resolve_right (fun h ↦ haNeB h.1)
        have hdjeq : dj = da :=
          hfunc'₀.2.2 a ((hab' a).mpr (.inr rfl)) dj hdj da hdaD hj1s hda
        have hdjsEq : djs = d' := by
          rcases (hhas' b djs).mp (hjsEq ▸ hj2) with hbs | ⟨_, hEqD'⟩
          · obtain ⟨q, hq, hbq⟩ := (hasPairM_iff _ _ _).mp hbs
            obtain ⟨x', hx', _, _, hxq⟩ := hfunc'₀.1 q hq
            exact (zf_mem_irrefl b ((zf_pair_inj hbq hxq).1 ▸ hx')).elim
          · exact hEqD'
        exact hjEq ▸ hdjeq ▸ hdjsEq ▸ hd'step
    · have hdEq : d = da := hfunc'₀.2.2 a ((hab' a).mpr (.inr rfl)) d hd da hdaD hsd hda
      have hd''Eq : d'' = d' := hd'uniq d'' ⟨hd'', hdEq ▸ hst⟩
      exact hd''Eq ▸ (hhas' b d').mpr (.inr ⟨rfl, rfl⟩)
  have hasApprox_ex : ∀ m : M, IsFiniteOrdinalM m →
      ∃ s : M, RelMem s 𝒫P ∧ IsApproxM step p D e₀ d₀ m s := by
    let φE : Language.setTheory.BoundedFormula Empty (k + 6) :=
      bdExMem (&(Fin.natAdd k 0)) (isApproxFormula k 7 step 2 3 4 5 6)
    have hφE (m : M) : φE.Realize Empty.elim (Fin.snoc (Fin.append p ![𝒫P, ω, D, e₀, d₀]) m) ↔
        ∃ s : M, RelMem s 𝒫P ∧ IsApproxM step p D e₀ d₀ m s := by
      simp only [φE, fin_snoc_append, realize_bdExMem, realize_bvar_M, Fin.append_right,
        fin_snoc5, fin_snoc6, Matrix.cons_val_zero, ← relMem_iff]
      refine exists_congr fun s ↦ and_congr Iff.rfl ?_
      exact realize_isApproxFormula step 2 3 4 5 6 p ![𝒫P, ω, D, e₀, d₀, m, s]
    intro m hm
    refine (hφE m).mp (zf_omega_induction φE (Fin.append p ![𝒫P, ω, D, e₀, d₀])
      (fun e he ↦ (hφE e).mpr ?_) (fun a b ha hab ih ↦ (hφE b).mpr ?_) m hm)
    · have heEq : e = e₀ := zf_empty_uniq he he₀
      have heEmpty := (emptyM_iff e).mp he
      obtain ⟨ms, hms⟩ := zf_succ e; have hms' := (succM_iff e ms).mp hms
      obtain ⟨p₀, hp₀⟩ := zf_pair e d₀
      obtain ⟨s, hs⟩ := zf_sing p₀; have hs' := (singM_iff p₀ s).mp hs
      have heω : RelMem e ω := (hω' e).mpr (isFiniteOrdinal_of_nat ((natM_zero_iff e).mpr he))
      have hsP : RelMem s 𝒫P := (h𝒫P s).mpr fun z hz ↦ by
        rw [(hs' z).mp hz]
        exact relMem_of_hasPair (hP'.1 e heω d₀ hd₀) hp₀
      refine ⟨s, hsP, ⟨ms, hms, (funcOnM_iff ms D s).mpr
        ⟨fun z hz ↦ ⟨e, (hms' e).mpr (.inr rfl), d₀, hd₀, ((hs' z).mp hz) ▸ hp₀⟩,
         fun x hx ↦ ?_, fun x _ y₁ _ y₂ _ h1 h2 ↦ ?_⟩⟩,
        heEq ▸ (hasPairM_iff s e d₀).mpr ⟨p₀, (hs' p₀).mpr rfl, hp₀⟩,
        fun j hj ↦ (heEmpty j hj).elim⟩
      · obtain rfl : x = e := ((hms' x).mp hx).elim (fun h ↦ (heEmpty x h).elim) id
        exact ⟨d₀, hd₀, (hasPairM_iff s x d₀).mpr ⟨p₀, (hs' p₀).mpr rfl, hp₀⟩⟩
      · rw [hasPairM_iff] at h1 h2
        obtain ⟨p1, hp1, hxp1⟩ := h1; obtain ⟨p2, hp2, hxp2⟩ := h2
        rw [(hs' p1).mp hp1] at hxp1; rw [(hs' p2).mp hp2] at hxp2
        exact (zf_pair_inj hxp1 hp₀).2.trans (zf_pair_inj hxp2 hp₀).2.symm
    · obtain ⟨s, hs𝒫, hsApprox⟩ := (hφE a).mp ih
      obtain ⟨s', hs'𝒫, hs'Approx, _⟩ := hasApprox_step ha hab hs𝒫 hsApprox
      exact ⟨s', hs'𝒫, hs'Approx⟩
  let φF : Language.setTheory.BoundedFormula Empty (k + 7) :=
    bdExMem (&(Fin.natAdd (m := 7) k 0)) (bdExMem (&(Fin.natAdd (m := 8) k 4))
      (isApproxFormula k 9 step 1 2 3 7 8 ⊓
       bdExMem (&(Fin.natAdd (m := 9) k 1))
         (isKuratowskiPairFormula.substBound
           ![&(Fin.natAdd (m := 10) k 7), &(Fin.natAdd (m := 10) k 9),
             &(Fin.natAdd (m := 10) k 6)] ⊓
          memFormula (&(Fin.natAdd (m := 10) k 6)) (&(Fin.natAdd (m := 10) k 8)))))
  obtain ⟨F, hF⟩ := zf_sep (k := k + 5) φF (Fin.append p ![ω, D, e₀, d₀, 𝒫P]) P
  have hF_iff (z : M) : RelMem z F ↔ RelMem z P ∧ ∃ m : M, RelMem m ω ∧
      ∃ s : M, RelMem s 𝒫P ∧ IsApproxM step p D e₀ d₀ m s ∧
        ∃ d : M, RelMem d D ∧ PairM m d z ∧ RelMem z s := by
    refine (hF z).trans (and_congr_right fun _ ↦ ?_)
    simp only [φF, fin_snoc_append, realize_bdExMem, BoundedFormula.realize_inf, realize_bvar_M,
      Fin.append_right, fin_snoc5, fin_snoc6, fin_snoc7, fin_snoc8, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, ← relMem_iff]
    refine exists_congr fun m ↦ and_congr Iff.rfl <| exists_congr fun s ↦
      and_congr Iff.rfl <| and_congr
        (realize_isApproxFormula step 1 2 3 7 8 p ![ω, D, e₀, d₀, 𝒫P, P, z, m, s]) ?_
    simp only [realize_subst3, realize_memFormula, realize_bvar_M, Fin.append_right, fin_snoc9,
      Matrix.cons_val, ← pairM_iff_realize, ← relMem_iff]
  have hF_has (m d : M) (hm : RelMem m ω) (hd : RelMem d D) : HasPairM F m d ↔
      ∃ s : M, RelMem s 𝒫P ∧ IsApproxM step p D e₀ d₀ m s ∧ HasPairM s m d := by
    rw [hasPairM_iff]
    refine ⟨fun ⟨q, hqF, hqPair⟩ ↦ ?_, fun ⟨s, hs𝒫, hsApprox, hq⟩ ↦ ?_⟩
    · obtain ⟨_, m', _, s, hs𝒫, hsApprox, d', _, hqPair', hqs⟩ := (hF_iff q).mp hqF
      obtain ⟨rfl, rfl⟩ := zf_pair_inj hqPair hqPair'
      exact ⟨s, hs𝒫, hsApprox, (hasPairM_iff s m d).mpr ⟨q, hqs, hqPair⟩⟩
    · obtain ⟨q, hqs, hqPair⟩ := (hasPairM_iff s m d).mp hq
      exact ⟨q, (hF_iff q).mpr ⟨relMem_of_hasPair (hP'.1 m hm d hd) hqPair, m, hm, s, hs𝒫,
        hsApprox, d, hd, hqPair, hqs⟩, hqPair⟩
  have hF_func : FuncOnM ω D F := (funcOnM_iff ω D F).mpr
    ⟨fun q hq ↦ let ⟨_, m, hm, _, _, _, d, hd, hp, _⟩ := (hF_iff q).mp hq; ⟨m, hm, d, hd, hp⟩,
      fun m hm ↦ by
        obtain ⟨s, hs𝒫, hsApprox⟩ := hasApprox_ex m ((hω' m).mp hm)
        obtain ⟨ms, hms, hfunc⟩ := hsApprox.1
        obtain ⟨d, hd, hdm⟩ := ((funcOnM_iff ms D s).mp hfunc).2.1 m
          (((succM_iff m ms).mp hms m).mpr (.inr rfl))
        exact ⟨d, hd, (hF_has m d hm hd).mpr ⟨s, hs𝒫, hsApprox, hdm⟩⟩,
      fun m hm d₁ hd₁ d₂ hd₂ h1 h2 ↦ by
        obtain ⟨s₁, _, ha₁, h1s⟩ := (hF_has m d₁ hm hd₁).mp h1
        obtain ⟨s₂, _, ha₂, h2s⟩ := (hF_has m d₂ hm hd₂).mp h2
        obtain rfl := hasApprox_uniq ((hω' m).mp hm) ha₁ ha₂
        obtain ⟨ms, hms, hfunc⟩ := ha₁.1
        exact ((funcOnM_iff ms D s₁).mp hfunc).2.2 m
          (((succM_iff m ms).mp hms m).mpr (.inr rfl)) d₁ hd₁ d₂ hd₂ h1s h2s⟩
  refine ⟨F, hF_func, fun e he ↦ ?_, fun m s d d' hm hms hd hd' hFmd hst ↦ ?_⟩
  · have heEq : e = e₀ := zf_empty_uniq he he₀
    have heFin : IsFiniteOrdinalM e := isFiniteOrdinal_of_nat ((natM_zero_iff e).mpr he)
    have heω : RelMem e ω := (hω' e).mpr heFin
    obtain ⟨s, hs𝒫, hsApprox⟩ := hasApprox_ex e heFin
    exact (hF_has e d₀ heω hd₀).mpr ⟨s, hs𝒫, hsApprox, heEq ▸ hsApprox.2.1⟩
  · have hmω : RelMem m ω := (hω' m).mpr hm
    have hsω : RelMem s ω := (hω' s).mpr (zf_omega_succ_fin hm hms)
    obtain ⟨s₀, hs₀𝒫, hs₀Approx, hm_s₀⟩ := (hF_has m d hmω hd).mp hFmd
    obtain ⟨s', hs'𝒫, hs'Approx, hstep_s'⟩ := hasApprox_step hm hms hs₀𝒫 hs₀Approx
    exact (hF_has s d' hsω hd').mpr ⟨s', hs'𝒫, hs'Approx, hstep_s' d d' hd hd' hm_s₀ hst⟩

/-- Iteration of an internal function `f : D → D` over `ω_M` in any model of `zfTheory`. -/
theorem zf_omega_iter {ω D d₀ f : M} (hω : OmegaM ω) (hd₀ : RelMem d₀ D) (hf : FuncOnM D D f) :
    ∃ F : M, FuncOnM ω D F ∧ (∀ e : M, EmptyM e → HasPairM F e d₀) ∧
      ∀ m s d d' : M, IsFiniteOrdinalM m → SuccM m s → RelMem d D → RelMem d' D →
        HasPairM F m d → HasPairM f d d' → HasPairM F s d' := by
  have hf' := (funcOnM_iff D D f).mp hf
  let step : Language.setTheory.BoundedFormula Empty 4 :=
    hasPairFormula.substBound ![&0, &2, &3]
  have hstepR (x y z : M) :
      step.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc ![f] x) y) z) ↔ HasPairM f y z := by
    simp only [step, realize_subst3, fin_snoc1, fin_snoc2, fin_snoc3, realize_bvar_M,
      Matrix.cons_val_zero, Matrix.cons_val, ← hasPairM_iff_realize]
  obtain ⟨F, hF, hbase, hstepF⟩ := zf_omega_rec step ![f] hω hd₀ fun m d _ hd ↦ by
    obtain ⟨d', hd', hfd⟩ := hf'.2.1 d hd
    refine ⟨d', ⟨hd', (hstepR m d d').mpr hfd⟩, fun y ⟨hyD, hy⟩ ↦ ?_⟩
    exact hf'.2.2 d hd y hyD d' hd' ((hstepR m d y).mp hy) hfd
  exact ⟨F, hF, hbase, fun m s d d' hm hms hd hd' hFm hfdd' ↦
    hstepF m s d d' hm hms hd hd' hFm ((hstepR m d d').mpr hfdd')⟩

end OmegaRecursion

end Papers.arxiv_2309_11634
