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

public import Papers.arxiv_2309_11634.ZFRecursion

/-!
# Choice-Free Cancellation and Swallowing Laws in `zfTheory`

Internal `ZF` formalization of choice-free cardinal swallowing (`SwallowsM`), Hilbert's Hotel
characterization (`zf_swallows_iff_prod_omega`), Tarski--Lindenbaum subtraction
(`zf_sum_cancel_right_sub`), and finite-multiplier cancellation (`zf_add_mul_fin_le`,
`zf_add_mul_fin_cancel_le`, `zf_swallows_of_fin_mul_right`) inside any model `M` of `zfTheory`.

## Source correspondence

- `conway_dividing.tex`: internal `ZF` toolkit supporting
  Theorem 1 (`thm-shoe_division`, lines 55–82) via the Tarski--Lindenbaum cancellation method.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_11634

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula

/-! ### 1. Substitution, Separation, and Function-Builder Helpers -/

section Helpers

private abbrev BF := Language.setTheory.BoundedFormula Empty
private def kp {k : ℕ} (t₀ t₁ t₂ : Language.setTheory.Term (Empty ⊕ Fin k)) : BF k :=
  isKuratowskiPairFormula.substBound ![t₀, t₁, t₂]
private def hp {k : ℕ} (t₀ t₁ t₂ : Language.setTheory.Term (Empty ⊕ Fin k)) : BF k :=
  hasPairFormula.substBound ![t₀, t₁, t₂]

private lemma fin_snoc_empty {α : Type*} (b : α) : Fin.snoc ![] b = ![b] := by
  ext i; fin_cases i; rfl
private lemma fin_snoc_default {α : Type*} (b : α) :
    Fin.snoc (default : Fin 0 → α) b = ![b] := by ext i; fin_cases i; rfl
private lemma fin_snoc_cons {α : Type*} {n : ℕ} (a : α) (v : Fin n → α) (b : α) :
    Fin.snoc (Matrix.vecCons a v) b = Matrix.vecCons a (Fin.snoc v b) := by
  ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [Fin.snoc_last, ← Fin.succ_last, Matrix.cons_val_succ, Fin.snoc_last]
  · rw [Fin.snoc_castSucc]; refine Fin.cases rfl (fun k ↦ ?_) j; simp

private lemma fin_snoc_append {α : Type*} {k N : ℕ} (p : Fin k → α) (vs : Fin N → α) (w : α) :
    Fin.snoc (Fin.append p vs) w = Fin.append p (Fin.snoc vs w) := by
  ext i; refine Fin.lastCases ?_ (fun j ↦ Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j) i
  · have h : (Fin.last (k.add N) : Fin (k + N + 1)) = Fin.natAdd k (Fin.last N) := Fin.ext rfl
    rw [Fin.snoc_last, h, Fin.append_right, Fin.snoc_last]
  · have h : (Fin.castAdd N a).castSucc = Fin.castAdd (N + 1) a := Fin.ext rfl
    rw [Fin.snoc_castSucc, Fin.append_left, h, Fin.append_left]
  · have h : (Fin.natAdd k b).castSucc = Fin.natAdd k b.castSucc := Fin.ext rfl
    rw [Fin.snoc_castSucc, Fin.append_right, h, Fin.append_right, Fin.snoc_castSucc]

private lemma rbvar {M : Type*} [Language.setTheory.Structure M] {k : ℕ} (xs : Fin k → M)
    (i : Fin k) :
    (&i : Language.setTheory.Term (Empty ⊕ Fin k)).realize (Sum.elim Empty.elim xs) = xs i := rfl

private lemma rsubst {M : Type*} [Language.setTheory.Structure M] {k m : ℕ} (φ : BF m)
    (ts : Fin m → Language.setTheory.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ts).Realize Empty.elim xs ↔
      φ.Realize Empty.elim (fun i ↦ (ts i).realize (Sum.elim Empty.elim xs)) :=
  realize_substBound _ _ _ _

private lemma comp_vecCons {α β : Type*} {n : ℕ} (f : α → β) (a : α) (v : Fin n → α) :
    (fun i ↦ f (Matrix.vecCons a v i)) = Matrix.vecCons (f a) (fun i ↦ f (v i)) := by
  ext i; exact Fin.cases rfl (fun _ ↦ rfl) i

private lemma comp_vecEmpty {α β : Type*} (f : α → β) (v : Fin 0 → α) :
    (fun i ↦ f (v i)) = ![] := Subsingleton.elim _ _

private lemma rkp {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (t₀ t₁ t₂ : Language.setTheory.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (kp t₀ t₁ t₂).Realize Empty.elim xs ↔ PairM (t₀.realize (Sum.elim Empty.elim xs))
      (t₁.realize (Sum.elim Empty.elim xs)) (t₂.realize (Sum.elim Empty.elim xs)) := by
  rw [kp, rsubst, comp_vecCons, comp_vecCons, comp_vecCons, comp_vecEmpty, pairM_iff_realize]

private lemma rhp {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (t₀ t₁ t₂ : Language.setTheory.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (hp t₀ t₁ t₂).Realize Empty.elim xs ↔ HasPairM (t₀.realize (Sum.elim Empty.elim xs))
      (t₁.realize (Sum.elim Empty.elim xs)) (t₂.realize (Sum.elim Empty.elim xs)) := by
  rw [hp, rsubst, comp_vecCons, comp_vecCons, comp_vecCons, comp_vecEmpty, hasPairM_iff_realize]

private def substK1 {k N : ℕ} (φ : BF (k + 1)) (t₀ : Language.setTheory.Term (Empty ⊕ Fin (k +
    N))) :
    BF (k + N) := φ.substBound (Fin.snoc (fun i : Fin k ↦ &(Fin.castAdd N i)) t₀)

private lemma rsubstK1 {M : Type*} [Language.setTheory.Structure M] {k N : ℕ} (φ : BF (k + 1))
    (t₀ : Language.setTheory.Term (Empty ⊕ Fin (k + N))) (p : Fin k → M) (vs : Fin N → M) :
    (substK1 φ t₀).Realize Empty.elim (Fin.append p vs) ↔
      φ.Realize Empty.elim (Fin.snoc p (t₀.realize (Sum.elim Empty.elim (Fin.append p vs)))) := by
  refine (realize_substBound _ _ _ _).trans <| iff_of_eq <| congrArg _ ?_
  ext i; exact Fin.lastCases (by simp) (fun j ↦ by simp [Fin.append_left]) i

private def substK2 {k N : ℕ} (φ : BF (k + 2))
    (t₀ t₁ : Language.setTheory.Term (Empty ⊕ Fin (k + N))) : BF (k + N) :=
  φ.substBound (Fin.snoc (Fin.snoc (fun i : Fin k ↦ &(Fin.castAdd N i)) t₀) t₁)

private lemma rsubstK2 {M : Type*} [Language.setTheory.Structure M] {k N : ℕ} (φ : BF (k + 2))
    (t₀ t₁ : Language.setTheory.Term (Empty ⊕ Fin (k + N))) (p : Fin k → M) (vs : Fin N → M) :
    (substK2 φ t₀ t₁).Realize Empty.elim (Fin.append p vs) ↔ φ.Realize Empty.elim (Fin.snoc
      (Fin.snoc p (t₀.realize (Sum.elim Empty.elim (Fin.append p vs))))
      (t₁.realize (Sum.elim Empty.elim (Fin.append p vs)))) := by
  refine (realize_substBound _ _ _ _).trans <| iff_of_eq <| congrArg _ ?_
  ext i
  exact Fin.lastCases (by simp) (Fin.lastCases (by simp) (fun j ↦ by simp [Fin.append_left])) i

end Helpers

section Builders
variable {M : Type*} [Language.setTheory.Structure M] [hM : M ⊨ zfTheory]

/-- Separation of a subset `S ⊆ A` defined by an arbitrary `(k + 1)`-ary formula `φ(p, z)`. -/
theorem zf_subset_of_formula {k : ℕ}
    (φ : Language.setTheory.BoundedFormula Empty (k + 1)) (p : Fin k → M) (A : M) :
    ∃ S : M, SubsetM S A ∧
      ∀ z : M, RelMem z S ↔ RelMem z A ∧ φ.Realize Empty.elim (Fin.snoc p z) := by
  obtain ⟨S, hS⟩ := zf_sep (k := k) (substK1 (N := 2) φ (&(Fin.natAdd (m := 2) k 1))) p A
  refine ⟨S, (subsetM_iff _ _).mpr fun z hz ↦ ((hS z).mp hz).1, fun z ↦ (hS z).trans ?_⟩
  have hvec : Fin.snoc (Fin.snoc p A) z = Fin.append p ![A, z] := by
    ext i; refine Fin.lastCases ?_ (Fin.lastCases ?_ (fun j ↦ ?_)) i
    · have h : (Fin.last (k + 1) : Fin (k + 2)) = Fin.natAdd k (1 : Fin 2) := Fin.ext rfl
      rw [Fin.snoc_last, h, Fin.append_right]; rfl
    · have h : (Fin.last k).castSucc = Fin.natAdd k (0 : Fin 2) := Fin.ext (Nat.add_zero k).symm
      rw [Fin.snoc_castSucc, Fin.snoc_last, h, Fin.append_right]; rfl
    · have h : j.castSucc.castSucc = Fin.castAdd 2 j := Fin.ext rfl
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc, h, Fin.append_left]
  rw [hvec, rsubstK1]; simp [Fin.append_right]

/-- Construction of an internal function `f : A → B` from a functional formula `φ(p, a, b)`. -/
theorem zf_func_of_unique {k : ℕ}
    (φ : Language.setTheory.BoundedFormula Empty (k + 2)) (p : Fin k → M) (A B : M)
    (huniq : ∀ a : M, RelMem a A →
      ∃! b : M, RelMem b B ∧ φ.Realize Empty.elim (Fin.snoc (Fin.snoc p a) b)) :
    ∃ f : M, FuncOnM A B f ∧
      ∀ a b : M, RelMem a A → RelMem b B →
        (HasPairM f a b ↔ φ.Realize Empty.elim (Fin.snoc (Fin.snoc p a) b)) := by
  obtain ⟨P, hP⟩ := zf_prod A B; have hP' := (prodM_iff A B P).mp hP
  let ψ : BF ((k + 2) + 2) :=
    bdExMem (&(Fin.natAdd (m := 4) k 0)) (bdExMem (&(Fin.natAdd (m := 5) k 1))
      (kp (&(Fin.natAdd (m := 6) k 4)) (&(Fin.natAdd (m := 6) k 5)) (&(Fin.natAdd (m := 6) k 3)) ⊓
       substK2 (N := 6) φ (&(Fin.natAdd (m := 6) k 4)) (&(Fin.natAdd (m := 6) k 5))))
  obtain ⟨f, hf⟩ := zf_sep (k := k + 2) ψ (Fin.append p ![A, B]) P
  have hψ (z : M) : ψ.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.append p ![A, B]) P) z) ↔
      ∃ a : M, RelMem a A ∧ ∃ b : M, RelMem b B ∧ PairM a b z ∧
        φ.Realize Empty.elim (Fin.snoc (Fin.snoc p a) b) := by
    simp only [ψ, fin_snoc_append, realize_bdExMem, BoundedFormula.realize_inf, rkp, rbvar,
      Fin.append_right, fin_snoc_empty, fin_snoc_cons, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, ← relMem_iff]
    refine exists_congr fun a ↦ and_congr Iff.rfl <| exists_congr fun b ↦
      and_congr Iff.rfl <| and_congr Iff.rfl ?_; rw [rsubstK2]; simp [Fin.append_right]
  have hhas (a b : M) : HasPairM f a b ↔ RelMem a A ∧ RelMem b B ∧
      φ.Realize Empty.elim (Fin.snoc (Fin.snoc p a) b) := by
    rw [hasPairM_iff]; refine ⟨fun ⟨q, hq, hab⟩ ↦ ?_, fun ⟨ha, hb, hφ⟩ ↦ ?_⟩
    · obtain ⟨a', ha', b', hb', hq', hφ⟩ := (hψ q).mp ((hf q).mp hq).2
      obtain ⟨rfl, rfl⟩ := zf_pair_inj hab hq'; exact ⟨ha', hb', hφ⟩
    · obtain ⟨q, hq⟩ := zf_pair a b
      exact ⟨q, (hf q).mpr ⟨relMem_of_hasPair (hP'.1 a ha b hb) hq,
        (hψ q).mpr ⟨a, ha, b, hb, hq, hφ⟩⟩, hq⟩
  refine ⟨f, (funcOnM_iff A B f).mpr
    ⟨fun q hq ↦ let ⟨a, ha, b, hb, hq', _⟩ := (hψ q).mp ((hf q).mp hq).2; ⟨a, ha, b, hb, hq'⟩,
      fun a ha ↦ let ⟨b, hb, _⟩ := huniq a ha; ⟨b, hb.1, (hhas a b).mpr ⟨ha, hb.1, hb.2⟩⟩,
      fun a ha b₁ hb₁ b₂ hb₂ h1 h2 ↦ by
        obtain ⟨_, _, hu⟩ := huniq a ha
        exact (hu b₁ ⟨hb₁, ((hhas a b₁).mp h1).2.2⟩).trans
          (hu b₂ ⟨hb₂, ((hhas a b₂).mp h2).2.2⟩).symm⟩,
    fun a b ha hb ↦ by rw [hhas a b]; exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨ha, hb, h⟩⟩⟩

private lemma zf_inj_of_unique {k : ℕ} (φ : BF (k + 2)) (p : Fin k → M) (A B : M)
    (huniq : ∀ a : M, RelMem a A →
      ∃! b : M, RelMem b B ∧ φ.Realize Empty.elim (Fin.snoc (Fin.snoc p a) b))
    (hinj : ∀ a₁ a₂ b : M, RelMem a₁ A → RelMem a₂ A → RelMem b B →
      φ.Realize Empty.elim (Fin.snoc (Fin.snoc p a₁) b) →
      φ.Realize Empty.elim (Fin.snoc (Fin.snoc p a₂) b) → a₁ = a₂) : ∃ f : M, InjM A B f := by
  obtain ⟨f, hf, hhas⟩ := zf_func_of_unique φ p A B huniq
  exact ⟨f, (injM_iff A B f).mpr ⟨hf, fun a₁ ha₁ a₂ ha₂ b hb h1 h2 ↦
    hinj a₁ a₂ b ha₁ ha₂ hb ((hhas a₁ b ha₁ hb).mp h1) ((hhas a₂ b ha₂ hb).mp h2)⟩⟩

private lemma zf_bij_of_unique {k : ℕ} (φ : BF (k + 2)) (p : Fin k → M) (A B : M)
    (huniq : ∀ a : M, RelMem a A →
      ∃! b : M, RelMem b B ∧ φ.Realize Empty.elim (Fin.snoc (Fin.snoc p a) b))
    (huniq_inv : ∀ b : M, RelMem b B →
      ∃! a : M, RelMem a A ∧ φ.Realize Empty.elim (Fin.snoc (Fin.snoc p a) b)) : EquinM A B := by
  obtain ⟨f, hf, hhas⟩ := zf_func_of_unique φ p A B huniq
  refine (equinM_iff A B).mpr ⟨f, (bijectionM_iff A B f).mpr ⟨hf,
    fun a₁ ha₁ a₂ ha₂ b hb h1 h2 ↦ by
      obtain ⟨_, _, hu⟩ := huniq_inv b hb
      exact (hu a₁ ⟨ha₁, (hhas a₁ b ha₁ hb).mp h1⟩).trans
        (hu a₂ ⟨ha₂, (hhas a₂ b ha₂ hb).mp h2⟩).symm,
    fun b hb ↦ let ⟨a, ha, _⟩ := huniq_inv b hb; ⟨a, ha.1, (hhas a b ha.1 hb).mpr ha.2⟩⟩⟩

/-- Inclusion injection from `SubsetM A B`. -/
theorem zf_inj_of_subset {A B : M} (hAB : SubsetM A B) : ∃ f : M, InjM A B f := by
  let φ : BF 2 := (&0 =' &1)
  have hφ (a b : M) : φ.Realize Empty.elim (Fin.snoc (Fin.snoc default a) b) ↔ a = b := by
    simp only [φ, BoundedFormula.realize_bdEqual, fin_snoc_default, fin_snoc_empty, fin_snoc_cons,
      rbvar, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact zf_inj_of_unique φ default A B
    (fun a ha ↦ ⟨a, ⟨(subsetM_iff A B).mp hAB a ha, (hφ a a).mpr rfl⟩,
      fun y ⟨_, hy⟩ ↦ ((hφ a y).mp hy).symm⟩)
    (fun a₁ a₂ b _ _ _ h1 h2 ↦ ((hφ a₁ b).mp h1).trans ((hφ a₂ b).mp h2).symm)

/-- Precomposition of an injection with an equinumerosity. -/
theorem zf_inj_comp_left {A₁ A₂ B : M} (hA : EquinM A₁ A₂) (hg : ∃ g : M, InjM A₂ B g) :
    ∃ h : M, InjM A₁ B h := by
  obtain ⟨f, hf⟩ := (equinM_iff A₁ A₂).mp hA; obtain ⟨g, hg⟩ := hg
  obtain ⟨h, hh, _⟩ := zf_inj_comp hf.injM hg; exact ⟨h, hh⟩

/-- Postcomposition of an injection with an equinumerosity. -/
theorem zf_inj_comp_right {A B₁ B₂ : M} (hf : ∃ f : M, InjM A B₁ f) (hB : EquinM B₁ B₂) :
    ∃ h : M, InjM A B₂ h := by
  obtain ⟨f, hf⟩ := hf; obtain ⟨g, hg⟩ := (equinM_iff B₁ B₂).mp hB
  obtain ⟨h, hh, _⟩ := zf_inj_comp hf hg.injM; exact ⟨h, hh⟩

/-- Commutativity of internal Cartesian products `A × B ≃ B × A`. -/
theorem zf_prod_comm {A B P : M} (hP : ProdM A B P) :
    ∃ P' : M, ProdM B A P' ∧ EquinM P P' := by
  obtain ⟨P', hP'⟩ := zf_prod B A
  have hP0 := (prodM_iff A B P).mp hP; have hP1 := (prodM_iff B A P').mp hP'
  let φ : BF 4 := bdExMem (&0) (bdExMem (&1) (kp (&4) (&5) (&2) ⊓ kp (&5) (&4) (&3)))
  have hφ (x y : M) : φ.Realize Empty.elim (Fin.snoc (Fin.snoc ![A, B] x) y) ↔
      ∃ a : M, RelMem a A ∧ ∃ b : M, RelMem b B ∧ PairM a b x ∧ PairM b a y := by
    simp only [φ, realize_bdExMem, BoundedFormula.realize_inf, rkp, fin_snoc_empty, fin_snoc_cons,
      rbvar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← relMem_iff]
  refine ⟨P', hP', zf_bij_of_unique φ ![A, B] P P' (fun x hx ↦ ?_) (fun y hy ↦ ?_)⟩
  · obtain ⟨a, ha, b, hb, hpx⟩ := hP0.2 x hx; obtain ⟨y, hy⟩ := zf_pair b a
    refine ⟨y, ⟨relMem_of_hasPair (hP1.1 b hb a ha) hy, (hφ x y).mpr ⟨a, ha, b, hb, hpx, hy⟩⟩,
      fun y' ⟨_, hy'⟩ ↦ ?_⟩
    obtain ⟨_, _, _, _, hpx', hpy'⟩ := (hφ x y').mp hy'
    obtain ⟨rfl, rfl⟩ := zf_pair_inj hpx hpx'; exact zf_pair_uniq hpy' hy
  · obtain ⟨b, hb, a, ha, hpy⟩ := hP1.2 y hy; obtain ⟨x, hx⟩ := zf_pair a b
    refine ⟨x, ⟨relMem_of_hasPair (hP0.1 a ha b hb) hx, (hφ x y).mpr ⟨a, ha, b, hb, hx, hpy⟩⟩,
      fun x' ⟨_, hx'⟩ ↦ ?_⟩
    obtain ⟨_, _, _, _, hpx', hpy'⟩ := (hφ x' y).mp hx'
    obtain ⟨rfl, rfl⟩ := zf_pair_inj hpy hpy'; exact zf_pair_uniq hpx' hx

omit hM in
/-- Product with the empty set is empty. -/
theorem zf_prod_zero_empty {e A P : M} (he : EmptyM e) (hP : ProdM e A P) : EmptyM P := by
  rw [emptyM_iff] at he ⊢; rw [prodM_iff] at hP
  intro z hz; obtain ⟨a, ha, _⟩ := hP.2 z hz; exact he a ha

private lemma zf_prod_sing_equin {u s A P : M} (hs : SingM u s) (hP : ProdM s A P) :
    EquinM P A := by
  have hs' := (singM_iff u s).mp hs; have hP' := (prodM_iff s A P).mp hP
  let φ : BF 3 := kp (&0) (&2) (&1)
  have hφ (x y : M) : φ.Realize Empty.elim (Fin.snoc (Fin.snoc ![u] x) y) ↔ PairM u y x := by
    simp only [φ, rkp, fin_snoc_empty, fin_snoc_cons, rbvar, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
  refine zf_bij_of_unique φ ![u] P A (fun x hx ↦ ?_) (fun y hy ↦ ?_)
  · obtain ⟨a, ha, y, hy, hpx⟩ := hP'.2 x hx; obtain rfl := (hs' a).mp ha
    exact ⟨y, ⟨hy, (hφ x y).mpr hpx⟩, fun y' ⟨_, hy'⟩ ↦ (zf_pair_inj ((hφ x y').mp hy') hpx).2⟩
  · obtain ⟨x, hx⟩ := zf_pair u y
    exact ⟨x, ⟨relMem_of_hasPair (hP'.1 u ((hs' u).mpr rfl) y hy) hx, (hφ x y).mpr hx⟩,
      fun x' ⟨_, hx'⟩ ↦ zf_pair_uniq ((hφ x' y).mp hx') hx⟩

/-- Product with internal `1` (`NatM 1 oneM`) is equinumerous to `A`. -/
theorem zf_prod_one_equin {oneM A P : M} (h1 : NatM 1 oneM) (hP : ProdM oneM A P) :
    EquinM P A := by
  obtain ⟨e, he, hs⟩ := (natM_succ_iff 0 oneM).mp h1
  have he' := (emptyM_iff e).mp ((natM_zero_iff e).mp he)
  exact zf_prod_sing_equin ((singM_iff e oneM).mpr fun z ↦
    ((succM_iff e oneM).mp hs z).trans ⟨fun h ↦ h.elim (fun hz ↦ (he' z hz).elim) id, .inr⟩) hP

/-- Disjoint sum with empty left summand is equinumerous to the right summand. -/
theorem zf_disjointSum_empty_left {e B z0 z1 S : M} (he : EmptyM e)
    (hS : DisjointSumM e B z0 z1 S) : EquinM S B := by
  have he' := (emptyM_iff e).mp he; have hS' := (disjointSumM_iff e B z0 z1 S).mp hS
  let φ : BF 3 := kp (&0) (&2) (&1)
  have hφ (x y : M) : φ.Realize Empty.elim (Fin.snoc (Fin.snoc ![z1] x) y) ↔ PairM z1 y x := by
    simp only [φ, rkp, fin_snoc_empty, fin_snoc_cons, rbvar, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
  refine zf_bij_of_unique φ ![z1] S B (fun x hx ↦ ?_) (fun y hy ↦ ?_)
  · rcases (hS'.2.2.2 x).mp hx with ⟨a, ha, _⟩ | ⟨b, hb, hpx⟩
    · exact (he' a ha).elim
    · exact ⟨b, ⟨hb, (hφ x b).mpr hpx⟩, fun b' ⟨_, hb'⟩ ↦ (zf_pair_inj ((hφ x b').mp hb') hpx).2⟩
  · obtain ⟨x, hx⟩ := zf_pair z1 y
    exact ⟨x, ⟨(hS'.2.2.2 x).mpr (.inr ⟨y, hy, hx⟩), (hφ x y).mpr hx⟩,
      fun x' ⟨_, hx'⟩ ↦ zf_pair_uniq ((hφ x' y).mp hx') hx⟩

/-- Commutativity of internal disjoint sums. -/
theorem zf_disjointSum_comm {A B z0 z1 S w0 w1 S' : M}
    (hS : DisjointSumM A B z0 z1 S) (hS' : DisjointSumM B A w0 w1 S') : EquinM S S' := by
  have h1 := (disjointSumM_iff A B z0 z1 S).mp hS
  have h2 := (disjointSumM_iff B A w0 w1 S').mp hS'
  let φ : BF 8 := (bdExMem (&0) (kp (&2) (&8) (&6) ⊓ kp (&5) (&8) (&7))) ⊔
    (bdExMem (&1) (kp (&3) (&8) (&6) ⊓ kp (&4) (&8) (&7)))
  have hφ (x y : M) : φ.Realize Empty.elim (Fin.snoc (Fin.snoc ![A, B, z0, z1, w0, w1] x) y) ↔
      (∃ a : M, RelMem a A ∧ PairM z0 a x ∧ PairM w1 a y) ∨
      (∃ b : M, RelMem b B ∧ PairM z1 b x ∧ PairM w0 b y) := by
    simp only [φ, BoundedFormula.realize_sup, realize_bdExMem, BoundedFormula.realize_inf, rkp,
      fin_snoc_empty, fin_snoc_cons, rbvar, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, ← relMem_iff]
  refine zf_bij_of_unique φ ![A, B, z0, z1, w0, w1] S S' (fun x hx ↦ ?_) (fun y hy ↦ ?_)
  · rcases (h1.2.2.2 x).mp hx with ⟨a, ha, hpx⟩ | ⟨b, hb, hpx⟩
    · obtain ⟨y, hy⟩ := zf_pair w1 a
      refine ⟨y, ⟨(h2.2.2.2 y).mpr (.inr ⟨a, ha, hy⟩), (hφ x y).mpr (.inl ⟨a, ha, hpx, hy⟩)⟩,
        fun y' ⟨_, hy'⟩ ↦ ?_⟩
      rcases (hφ x y').mp hy' with ⟨_, _, hpx', hpy'⟩ | ⟨_, _, hpx', _⟩
      · obtain rfl := (zf_pair_inj hpx hpx').2; exact zf_pair_uniq hpy' hy
      · exact (h1.2.2.1 (zf_pair_inj hpx hpx').1).elim
    · obtain ⟨y, hy⟩ := zf_pair w0 b
      refine ⟨y, ⟨(h2.2.2.2 y).mpr (.inl ⟨b, hb, hy⟩), (hφ x y).mpr (.inr ⟨b, hb, hpx, hy⟩)⟩,
        fun y' ⟨_, hy'⟩ ↦ ?_⟩
      rcases (hφ x y').mp hy' with ⟨_, _, hpx', _⟩ | ⟨_, _, hpx', hpy'⟩
      · exact (h1.2.2.1 (zf_pair_inj hpx' hpx).1).elim
      · obtain rfl := (zf_pair_inj hpx hpx').2; exact zf_pair_uniq hpy' hy
  · rcases (h2.2.2.2 y).mp hy with ⟨b, hb, hpy⟩ | ⟨a, ha, hpy⟩
    · obtain ⟨x, hx⟩ := zf_pair z1 b
      refine ⟨x, ⟨(h1.2.2.2 x).mpr (.inr ⟨b, hb, hx⟩), (hφ x y).mpr (.inr ⟨b, hb, hx, hpy⟩)⟩,
        fun x' ⟨_, hx'⟩ ↦ ?_⟩
      rcases (hφ x' y).mp hx' with ⟨_, _, _, hpy'⟩ | ⟨_, _, hpx', hpy'⟩
      · exact (h2.2.2.1 (zf_pair_inj hpy hpy').1).elim
      · obtain rfl := (zf_pair_inj hpy hpy').2; exact zf_pair_uniq hpx' hx
    · obtain ⟨x, hx⟩ := zf_pair z0 a
      refine ⟨x, ⟨(h1.2.2.2 x).mpr (.inl ⟨a, ha, hx⟩), (hφ x y).mpr (.inl ⟨a, ha, hx, hpy⟩)⟩,
        fun x' ⟨_, hx'⟩ ↦ ?_⟩
      rcases (hφ x' y).mp hx' with ⟨_, _, hpx', hpy'⟩ | ⟨_, _, _, hpy'⟩
      · obtain rfl := (zf_pair_inj hpy hpy').2; exact zf_pair_uniq hpx' hx
      · exact (h2.2.2.1 (zf_pair_inj hpy' hpy).1).elim

/-- Disjoint sum with empty right summand is equinumerous to the left summand. -/
theorem zf_disjointSum_empty_right {A e z0 z1 S : M} (he : EmptyM e)
    (hS : DisjointSumM A e z0 z1 S) : EquinM S A := by
  obtain ⟨w0, w1, S', hS'⟩ := zf_disjointSum e A
  exact zf_bij_trans (zf_disjointSum_comm hS hS') (zf_disjointSum_empty_left he hS')

private lemma disjointSum_tag_eq {A B z0 z1 S A' B' w0 w1 S' : M}
    (h1 : DisjointSumM A B z0 z1 S) (h2 : DisjointSumM A' B' w0 w1 S') : w0 = z0 ∧ w1 = z1 := by
  have h1' := (disjointSumM_iff A B z0 z1 S).mp h1
  have h2' := (disjointSumM_iff A' B' w0 w1 S').mp h2
  have hw0 : w0 = z0 := zf_empty_uniq h2'.1 h1'.1
  exact ⟨hw0, zf_ext fun z ↦ ((succM_iff w0 w1).mp h2'.2.1 z).trans
    (hw0 ▸ ((succM_iff z0 z1).mp h1'.2.1 z).symm)⟩

/-- Associativity of internal disjoint sums `(A ⊕ B) ⊕ C ≃ A ⊕ (B ⊕ C)`. -/
theorem zf_disjointSum_assoc {A B C z0 z1 SAB w0 w1 SABC u0 u1 SBC v0 v1 S' : M}
    (hSAB : DisjointSumM A B z0 z1 SAB) (hSABC : DisjointSumM SAB C w0 w1 SABC)
    (hSBC : DisjointSumM B C u0 u1 SBC) (hS' : DisjointSumM A SBC v0 v1 S') :
    EquinM SABC S' := by
  obtain ⟨hw0, hw1⟩ := disjointSum_tag_eq hSAB hSABC
  obtain ⟨hu0, hu1⟩ := disjointSum_tag_eq hSAB hSBC
  obtain ⟨hv0, hv1⟩ := disjointSum_tag_eq hSAB hS'
  have h1 := (disjointSumM_iff A B z0 z1 SAB).mp hSAB
  have h2 := hw0 ▸ hw1 ▸ (disjointSumM_iff SAB C w0 w1 SABC).mp hSABC
  have h3 := hu0 ▸ hu1 ▸ (disjointSumM_iff B C u0 u1 SBC).mp hSBC
  have h4 := hv0 ▸ hv1 ▸ (disjointSumM_iff A SBC v0 v1 S').mp hS'
  let φ : BF 7 := (bdExMem (&0) (∃' (kp (&3) (&7) (&8) ⊓ kp (&3) (&8) (&5) ⊓ kp (&3) (&7) (&6)))) ⊔
    (bdExMem (&1) (∃' ∃' (kp (&4) (&7) (&8) ⊓ kp (&3) (&8) (&5) ⊓ kp (&3) (&7) (&9) ⊓
      kp (&4) (&9) (&6)))) ⊔
    (bdExMem (&2) (∃' (kp (&4) (&7) (&5) ⊓ kp (&4) (&7) (&8) ⊓ kp (&4) (&8) (&6))))
  have hφ (x y : M) : φ.Realize Empty.elim (Fin.snoc (Fin.snoc ![A, B, C, z0, z1] x) y) ↔
      (∃ a : M, RelMem a A ∧ ∃ s : M, PairM z0 a s ∧ PairM z0 s x ∧ PairM z0 a y) ∨
      (∃ b : M, RelMem b B ∧ ∃ s t : M,
        PairM z1 b s ∧ PairM z0 s x ∧ PairM z0 b t ∧ PairM z1 t y) ∨
      (∃ c : M, RelMem c C ∧ ∃ t : M, PairM z1 c x ∧ PairM z1 c t ∧ PairM z1 t y) := by
    simp only [φ, BoundedFormula.realize_sup, realize_bdExMem, BoundedFormula.realize_ex,
      BoundedFormula.realize_inf, rkp, fin_snoc_empty, fin_snoc_cons, rbvar, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, ← relMem_iff, or_assoc, and_assoc]
  refine zf_bij_of_unique φ ![A, B, C, z0, z1] SABC S' (fun x hx ↦ ?_) (fun y hy ↦ ?_)
  · rcases (h2.2.2.2 x).mp hx with ⟨s, hs, hpx⟩ | ⟨c, hc, hpx⟩
    · rcases (h1.2.2.2 s).mp hs with ⟨a, ha, hps⟩ | ⟨b, hb, hps⟩
      · obtain ⟨y, hy⟩ := zf_pair z0 a
        refine ⟨y, ⟨(h4.2.2.2 y).mpr (.inl ⟨a, ha, hy⟩),
          (hφ x y).mpr (.inl ⟨a, ha, s, hps, hpx, hy⟩)⟩, fun y' ⟨_, hy'⟩ ↦ ?_⟩
        rcases (hφ x y').mp hy' with ⟨_, _, _, hps', hpx', hpy'⟩ |
          ⟨_, _, _, _, hps', hpx', _, _⟩ | ⟨_, _, _, hpx', _, _⟩
        · obtain rfl := (zf_pair_inj hpx hpx').2; obtain rfl := (zf_pair_inj hps hps').2
          exact zf_pair_uniq hpy' hy
        · obtain rfl := (zf_pair_inj hpx hpx').2; exact (h1.2.2.1 (zf_pair_inj hps hps').1).elim
        · exact (h1.2.2.1 (zf_pair_inj hpx hpx').1).elim
      · obtain ⟨t, ht⟩ := zf_pair z0 b; obtain ⟨y, hy⟩ := zf_pair z1 t
        refine ⟨y, ⟨(h4.2.2.2 y).mpr (.inr ⟨t, (h3.2.2.2 t).mpr (.inl ⟨b, hb, ht⟩), hy⟩),
          (hφ x y).mpr (.inr (.inl ⟨b, hb, s, t, hps, hpx, ht, hy⟩))⟩, fun y' ⟨_, hy'⟩ ↦ ?_⟩
        rcases (hφ x y').mp hy' with ⟨_, _, _, hps', hpx', _⟩ |
          ⟨_, _, _, _, hps', hpx', ht', hpy'⟩ | ⟨_, _, _, hpx', _, _⟩
        · obtain rfl := (zf_pair_inj hpx hpx').2; exact (h1.2.2.1 (zf_pair_inj hps' hps).1).elim
        · obtain rfl := (zf_pair_inj hpx hpx').2; obtain rfl := (zf_pair_inj hps hps').2
          obtain rfl := zf_pair_uniq ht ht'; exact zf_pair_uniq hpy' hy
        · exact (h1.2.2.1 (zf_pair_inj hpx hpx').1).elim
    · obtain ⟨t, ht⟩ := zf_pair z1 c; obtain ⟨y, hy⟩ := zf_pair z1 t
      refine ⟨y, ⟨(h4.2.2.2 y).mpr (.inr ⟨t, (h3.2.2.2 t).mpr (.inr ⟨c, hc, ht⟩), hy⟩),
        (hφ x y).mpr (.inr (.inr ⟨c, hc, t, hpx, ht, hy⟩))⟩, fun y' ⟨_, hy'⟩ ↦ ?_⟩
      rcases (hφ x y').mp hy' with
        ⟨_, _, _, _, hpx', _⟩ | ⟨_, _, _, _, _, hpx', _, _⟩ | ⟨_, _, _, hpx', ht', hpy'⟩ <;>
        first | exact (h1.2.2.1 (zf_pair_inj hpx' hpx).1).elim |
          (obtain rfl := (zf_pair_inj hpx hpx').2; obtain rfl := zf_pair_uniq ht ht';
            exact zf_pair_uniq hpy' hy)
  · rcases (h4.2.2.2 y).mp hy with ⟨a, ha, hpy⟩ | ⟨t, ht, hpy⟩
    · obtain ⟨s, hs⟩ := zf_pair z0 a; obtain ⟨x, hx⟩ := zf_pair z0 s
      refine ⟨x, ⟨(h2.2.2.2 x).mpr (.inl ⟨s, (h1.2.2.2 s).mpr (.inl ⟨a, ha, hs⟩), hx⟩),
        (hφ x y).mpr (.inl ⟨a, ha, s, hs, hx, hpy⟩)⟩, fun x' ⟨_, hx'⟩ ↦ ?_⟩
      rcases (hφ x' y).mp hx' with
        ⟨_, _, s', hs', hx', hpy'⟩ | ⟨_, _, _, _, _, _, _, hpy'⟩ | ⟨_, _, _, _, _, hpy'⟩ <;>
        first | exact (h1.2.2.1 (zf_pair_inj hpy hpy').1).elim |
          (obtain rfl := (zf_pair_inj hpy hpy').2; obtain rfl := zf_pair_uniq hs' hs;
            exact zf_pair_uniq hx' hx)
    · rcases (h3.2.2.2 t).mp ht with ⟨b, hb, hpt⟩ | ⟨c, hc, hpt⟩
      · obtain ⟨s, hs⟩ := zf_pair z1 b; obtain ⟨x, hx⟩ := zf_pair z0 s
        refine ⟨x, ⟨(h2.2.2.2 x).mpr (.inl ⟨s, (h1.2.2.2 s).mpr (.inr ⟨b, hb, hs⟩), hx⟩),
          (hφ x y).mpr (.inr (.inl ⟨b, hb, s, t, hs, hx, hpt, hpy⟩))⟩, fun x' ⟨_, hx'⟩ ↦ ?_⟩
        rcases (hφ x' y).mp hx' with ⟨_, _, _, _, _, hpy'⟩ |
          ⟨_, _, s', t', hs', hx', hpt', hpy'⟩ | ⟨_, _, _, _, hpt', hpy'⟩
        · exact (h1.2.2.1 (zf_pair_inj hpy' hpy).1).elim
        · obtain rfl := (zf_pair_inj hpy hpy').2; obtain rfl := (zf_pair_inj hpt hpt').2
          obtain rfl := zf_pair_uniq hs' hs; exact zf_pair_uniq hx' hx
        · obtain rfl := (zf_pair_inj hpy hpy').2; exact (h1.2.2.1 (zf_pair_inj hpt hpt').1).elim
      · obtain ⟨x, hx⟩ := zf_pair z1 c
        refine ⟨x, ⟨(h2.2.2.2 x).mpr (.inr ⟨c, hc, hx⟩),
          (hφ x y).mpr (.inr (.inr ⟨c, hc, t, hx, hpt, hpy⟩))⟩, fun x' ⟨_, hx'⟩ ↦ ?_⟩
        rcases (hφ x' y).mp hx' with ⟨_, _, _, _, _, hpy'⟩ |
          ⟨_, _, _, _, _, _, hpt', hpy'⟩ | ⟨_, _, _, hx', hpt', hpy'⟩
        · exact (h1.2.2.1 (zf_pair_inj hpy' hpy).1).elim
        · obtain rfl := (zf_pair_inj hpy hpy').2; exact (h1.2.2.1 (zf_pair_inj hpt' hpt).1).elim
        · obtain rfl := (zf_pair_inj hpy hpy').2; obtain rfl := (zf_pair_inj hpt hpt').2
          exact zf_pair_uniq hx' hx

/-- Functorial map on disjoint sums of injections. -/
theorem zf_inj_disjointSum_map {A₁ A₂ B₁ B₂ f g z0 z1 S₁ w0 w1 S₂ : M}
    (hf : InjM A₁ A₂ f) (hg : InjM B₁ B₂ g) (hS₁ : DisjointSumM A₁ B₁ z0 z1 S₁)
    (hS₂ : DisjointSumM A₂ B₂ w0 w1 S₂) : ∃ h : M, InjM S₁ S₂ h := by
  obtain ⟨hw0, hw1⟩ := disjointSum_tag_eq hS₁ hS₂
  have hf' := (injM_iff A₁ A₂ f).mp hf; have hfF := (funcOnM_iff A₁ A₂ f).mp hf'.1
  have hg' := (injM_iff B₁ B₂ g).mp hg; have hgF := (funcOnM_iff B₁ B₂ g).mp hg'.1
  have h1 := (disjointSumM_iff A₁ B₁ z0 z1 S₁).mp hS₁
  have h2 := hw0 ▸ hw1 ▸ (disjointSumM_iff A₂ B₂ w0 w1 S₂).mp hS₂
  let ψ : BF 10 :=
    (bdExMem (&0) (bdExMem (&2) (kp (&6) (&10) (&8) ⊓ hp (&4) (&10) (&11) ⊓ kp (&6) (&11) (&9)))) ⊔
    (bdExMem (&1) (bdExMem (&3) (kp (&7) (&10) (&8) ⊓ hp (&5) (&10) (&11) ⊓ kp (&7) (&11) (&9))))
  have hψ (x y : M) :
      ψ.Realize Empty.elim (Fin.snoc (Fin.snoc ![A₁, B₁, A₂, B₂, f, g, z0, z1] x) y) ↔
      (∃ a₁ : M, RelMem a₁ A₁ ∧ ∃ a₂ : M, RelMem a₂ A₂ ∧
        PairM z0 a₁ x ∧ HasPairM f a₁ a₂ ∧ PairM z0 a₂ y) ∨
      (∃ b₁ : M, RelMem b₁ B₁ ∧ ∃ b₂ : M, RelMem b₂ B₂ ∧
        PairM z1 b₁ x ∧ HasPairM g b₁ b₂ ∧ PairM z1 b₂ y) := by
    simp only [ψ, BoundedFormula.realize_sup, realize_bdExMem, BoundedFormula.realize_inf, rkp, rhp,
      fin_snoc_empty, fin_snoc_cons, rbvar, Matrix.cons_val_zero, Matrix.cons_val, ← relMem_iff,
      and_assoc]
  refine zf_inj_of_unique ψ ![A₁, B₁, A₂, B₂, f, g, z0, z1] S₁ S₂ (fun x hx ↦ ?_)
    (fun x₁ x₂ y _ _ _ h1' h2' ↦ ?_)
  · rcases (h1.2.2.2 x).mp hx with ⟨a₁, ha₁, hpx⟩ | ⟨b₁, hb₁, hpx⟩
    · obtain ⟨a₂, ha₂, hfa⟩ := hfF.2.1 a₁ ha₁; obtain ⟨y, hy⟩ := zf_pair z0 a₂
      refine ⟨y, ⟨(h2.2.2.2 y).mpr (.inl ⟨a₂, ha₂, hy⟩),
        (hψ x y).mpr (.inl ⟨a₁, ha₁, a₂, ha₂, hpx, hfa, hy⟩)⟩, fun y' ⟨_, hy'⟩ ↦ ?_⟩
      rcases (hψ x y').mp hy' with ⟨_, _, a₂', ha₂', hpx', hfa', hpy'⟩ | ⟨_, _, _, _, hpx', _, _⟩
      · obtain rfl := (zf_pair_inj hpx hpx').2
        rw [hfF.2.2 a₁ ha₁ a₂' ha₂' a₂ ha₂ hfa' hfa] at hpy'; exact zf_pair_uniq hpy' hy
      · exact (h1.2.2.1 (zf_pair_inj hpx hpx').1).elim
    · obtain ⟨b₂, hb₂, hgb⟩ := hgF.2.1 b₁ hb₁; obtain ⟨y, hy⟩ := zf_pair z1 b₂
      refine ⟨y, ⟨(h2.2.2.2 y).mpr (.inr ⟨b₂, hb₂, hy⟩),
        (hψ x y).mpr (.inr ⟨b₁, hb₁, b₂, hb₂, hpx, hgb, hy⟩)⟩, fun y' ⟨_, hy'⟩ ↦ ?_⟩
      rcases (hψ x y').mp hy' with ⟨_, _, _, _, hpx', _, _⟩ | ⟨_, _, b₂', hb₂', hpx', hgb', hpy'⟩
      · exact (h1.2.2.1 (zf_pair_inj hpx' hpx).1).elim
      · obtain rfl := (zf_pair_inj hpx hpx').2
        rw [hgF.2.2 b₁ hb₁ b₂' hb₂' b₂ hb₂ hgb' hgb] at hpy'; exact zf_pair_uniq hpy' hy
  · rcases (hψ x₁ y).mp h1' with ⟨a₁, ha₁, a₂, ha₂, hx₁', hf₁, hy₁'⟩ |
        ⟨b₁, hb₁, b₂, hb₂, hx₁', hg₁, hy₁'⟩ <;>
      rcases (hψ x₂ y).mp h2' with ⟨a₁', ha₁', a₂', ha₂', hx₂', hf₂, hy₂'⟩ |
        ⟨b₁', hb₁', b₂', hb₂', hx₂', hg₂, hy₂'⟩
    · obtain rfl := (zf_pair_inj hy₁' hy₂').2
      rw [hf'.2 a₁ ha₁ a₁' ha₁' a₂ ha₂ hf₁ hf₂] at hx₁'; exact zf_pair_uniq hx₁' hx₂'
    · exact (h1.2.2.1 (zf_pair_inj hy₁' hy₂').1).elim
    · exact (h1.2.2.1 (zf_pair_inj hy₂' hy₁').1).elim
    · obtain rfl := (zf_pair_inj hy₁' hy₂').2
      rw [hg'.2 b₁ hb₁ b₁' hb₁' b₂ hb₂ hg₁ hg₂] at hx₁'; exact zf_pair_uniq hx₁' hx₂'

/-- Congruence of internal disjoint sums under equinumerosity. -/
theorem zf_disjointSum_congr {A₁ A₂ B₁ B₂ z0 z1 S₁ w0 w1 S₂ : M} (hA : EquinM A₁ A₂)
    (hB : EquinM B₁ B₂) (hS₁ : DisjointSumM A₁ B₁ z0 z1 S₁) (hS₂ : DisjointSumM A₂ B₂ w0 w1 S₂) :
    EquinM S₁ S₂ := by
  obtain ⟨f, hf⟩ := (equinM_iff A₁ A₂).mp hA; obtain ⟨f', hf', _⟩ := zf_func_inv hf
  obtain ⟨g, hg⟩ := (equinM_iff B₁ B₂).mp hB; obtain ⟨g', hg', _⟩ := zf_func_inv hg
  obtain ⟨_, hh₁⟩ := zf_inj_disjointSum_map hf.injM hg.injM hS₁ hS₂
  obtain ⟨_, hh₂⟩ := zf_inj_disjointSum_map hf'.injM hg'.injM hS₂ hS₁
  exact zf_cantor_bernstein hh₁ hh₂

private lemma zf_disjointSum_split_subset {A A₀ A₁ z0 z1 S : M} (hsub : SubsetM A₀ A)
    (hdiff : ∀ z : M, RelMem z A₁ ↔ RelMem z A ∧ ¬ RelMem z A₀)
    (hS : DisjointSumM A₁ A₀ z0 z1 S) : EquinM A S := by
  have hS' := (disjointSumM_iff A₁ A₀ z0 z1 S).mp hS
  let φ : BF 4 := kp (&0) (&3) (&2) ⊔ kp (&1) (&3) (&2)
  have hφ (x y : M) : φ.Realize Empty.elim (Fin.snoc (Fin.snoc ![z0, z1] x) y) ↔
      PairM z0 y x ∨ PairM z1 y x := by
    simp only [φ, BoundedFormula.realize_sup, rkp, fin_snoc_empty, fin_snoc_cons, rbvar,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine zf_bij_symm (zf_bij_of_unique φ ![z0, z1] S A (fun x hx ↦ ?_) (fun y hy ↦ ?_))
  · rcases (hS'.2.2.2 x).mp hx with ⟨a, ha, hpx⟩ | ⟨a, ha, hpx⟩
    · refine ⟨a, ⟨((hdiff a).mp ha).1, (hφ x a).mpr (.inl hpx)⟩, fun y ⟨_, hy⟩ ↦ ?_⟩
      rcases (hφ x y).mp hy with hpy | hpy
      · exact (zf_pair_inj hpy hpx).2
      · exact (hS'.2.2.1 (zf_pair_inj hpx hpy).1).elim
    · refine ⟨a, ⟨(subsetM_iff A₀ A).mp hsub a ha, (hφ x a).mpr (.inr hpx)⟩, fun y ⟨_, hy⟩ ↦ ?_⟩
      rcases (hφ x y).mp hy with hpy | hpy
      · exact (hS'.2.2.1 (zf_pair_inj hpy hpx).1).elim
      · exact (zf_pair_inj hpy hpx).2
  · by_cases hy0 : RelMem y A₀
    · obtain ⟨x, hx⟩ := zf_pair z1 y
      refine ⟨x, ⟨(hS'.2.2.2 x).mpr (.inr ⟨y, hy0, hx⟩), (hφ x y).mpr (.inr hx)⟩,
        fun x' ⟨hx', hφ'⟩ ↦ ?_⟩
      rcases (hφ x' y).mp hφ' with hpx' | hpx'
      · rcases (hS'.2.2.2 x').mp hx' with ⟨a, ha, hpa⟩ | ⟨_, _, hpa⟩
        · obtain rfl := (zf_pair_inj hpx' hpa).2; exact (((hdiff y).mp ha).2 hy0).elim
        · exact (hS'.2.2.1 (zf_pair_inj hpx' hpa).1).elim
      · exact zf_pair_uniq hpx' hx
    · obtain ⟨x, hx⟩ := zf_pair z0 y
      refine ⟨x, ⟨(hS'.2.2.2 x).mpr (.inl ⟨y, (hdiff y).mpr ⟨hy, hy0⟩, hx⟩),
        (hφ x y).mpr (.inl hx)⟩, fun x' ⟨hx', hφ'⟩ ↦ ?_⟩
      rcases (hφ x' y).mp hφ' with hpx' | hpx'
      · exact zf_pair_uniq hpx' hx
      · rcases (hS'.2.2.2 x').mp hx' with ⟨_, _, hpa⟩ | ⟨a, ha, hpa⟩
        · exact (hS'.2.2.1 (zf_pair_inj hpa hpx').1).elim
        · obtain rfl := (zf_pair_inj hpx' hpa).2; exact (hy0 ha).elim

/-- Distributivity of product over disjoint union `(D₁ ⊔ D₂) × C ≃ (D₁ × C) ⊕ (D₂ × C)`. -/
theorem zf_prod_add_disjointSum {D₁ D₂ D C P P₁ P₂ z0 z1 S : M}
    (hcov : ∀ z : M, RelMem z D ↔ RelMem z D₁ ∨ RelMem z D₂)
    (hdisj : ∀ z : M, RelMem z D₁ → ¬ RelMem z D₂) (hP : ProdM D C P) (hP₁ : ProdM D₁ C P₁)
    (hP₂ : ProdM D₂ C P₂) (hS : DisjointSumM P₁ P₂ z0 z1 S) : EquinM P S := by
  have h0 := (prodM_iff D C P).mp hP; have h1 := (prodM_iff D₁ C P₁).mp hP₁
  have h2 := (prodM_iff D₂ C P₂).mp hP₂; have hS' := (disjointSumM_iff P₁ P₂ z0 z1 S).mp hS
  let φ : BF 7 := (bdExMem (&0) (bdExMem (&2) (kp (&7) (&8) (&5) ⊓ kp (&3) (&5) (&6)))) ⊔
    (bdExMem (&1) (bdExMem (&2) (kp (&7) (&8) (&5) ⊓ kp (&4) (&5) (&6))))
  have hφ (x y : M) : φ.Realize Empty.elim (Fin.snoc (Fin.snoc ![D₁, D₂, C, z0, z1] x) y) ↔
      (∃ d : M, RelMem d D₁ ∧ ∃ c : M, RelMem c C ∧ PairM d c x ∧ PairM z0 x y) ∨
      (∃ d : M, RelMem d D₂ ∧ ∃ c : M, RelMem c C ∧ PairM d c x ∧ PairM z1 x y) := by
    simp only [φ, BoundedFormula.realize_sup, realize_bdExMem, BoundedFormula.realize_inf, rkp,
      fin_snoc_empty, fin_snoc_cons, rbvar, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, ← relMem_iff]
  refine zf_bij_of_unique φ ![D₁, D₂, C, z0, z1] P S (fun x hx ↦ ?_) (fun y hy ↦ ?_)
  · obtain ⟨d, hd, c, hc, hpx⟩ := h0.2 x hx
    rcases (hcov d).mp hd with hd1 | hd2
    · obtain ⟨y, hy⟩ := zf_pair z0 x
      refine ⟨y, ⟨(hS'.2.2.2 y).mpr (.inl ⟨x, relMem_of_hasPair (h1.1 d hd1 c hc) hpx, hy⟩),
        (hφ x y).mpr (.inl ⟨d, hd1, c, hc, hpx, hy⟩)⟩, fun y' ⟨_, hy'⟩ ↦ ?_⟩
      rcases (hφ x y').mp hy' with ⟨_, _, _, _, _, hpy'⟩ | ⟨d', hd2, _, _, hpx', _⟩
      · exact zf_pair_uniq hpy' hy
      · exact (hdisj d hd1 ((zf_pair_inj hpx hpx').1 ▸ hd2)).elim
    · obtain ⟨y, hy⟩ := zf_pair z1 x
      refine ⟨y, ⟨(hS'.2.2.2 y).mpr (.inr ⟨x, relMem_of_hasPair (h2.1 d hd2 c hc) hpx, hy⟩),
        (hφ x y).mpr (.inr ⟨d, hd2, c, hc, hpx, hy⟩)⟩, fun y' ⟨_, hy'⟩ ↦ ?_⟩
      rcases (hφ x y').mp hy' with ⟨d', hd1, _, _, hpx', _⟩ | ⟨_, _, _, _, _, hpy'⟩
      · exact (hdisj d' hd1 ((zf_pair_inj hpx' hpx).1 ▸ hd2)).elim
      · exact zf_pair_uniq hpy' hy
  · rcases (hS'.2.2.2 y).mp hy with ⟨x, hx1, hpy⟩ | ⟨x, hx2, hpy⟩
    · obtain ⟨d, hd1, c, hc, hpx⟩ := h1.2 x hx1
      refine ⟨x, ⟨relMem_of_hasPair (h0.1 d ((hcov d).mpr (.inl hd1)) c hc) hpx,
        (hφ x y).mpr (.inl ⟨d, hd1, c, hc, hpx, hpy⟩)⟩, fun x' ⟨_, hx'⟩ ↦ ?_⟩
      rcases (hφ x' y).mp hx' with ⟨_, _, _, _, _, hpy'⟩ | ⟨_, _, _, _, _, hpy'⟩
      · exact (zf_pair_inj hpy' hpy).2
      · exact (hS'.2.2.1 (zf_pair_inj hpy hpy').1).elim
    · obtain ⟨d, hd2, c, hc, hpx⟩ := h2.2 x hx2
      refine ⟨x, ⟨relMem_of_hasPair (h0.1 d ((hcov d).mpr (.inr hd2)) c hc) hpx,
        (hφ x y).mpr (.inr ⟨d, hd2, c, hc, hpx, hpy⟩)⟩, fun x' ⟨_, hx'⟩ ↦ ?_⟩
      rcases (hφ x' y).mp hx' with ⟨_, _, _, _, _, hpy'⟩ | ⟨_, _, _, _, _, hpy'⟩
      · exact (hS'.2.2.1 (zf_pair_inj hpy' hpy).1).elim
      · exact (zf_pair_inj hpy' hpy).2

/-- Successor splitting for products `(m ∪ {m}) × C ≃ C ⊕ (m × C)`. -/
theorem zf_prod_succ_disjointSum {m s C P Pm z0 z1 S : M} (hs : SuccM m s)
    (hP : ProdM s C P) (hPm : ProdM m C Pm) (hS : DisjointSumM C Pm z0 z1 S) : EquinM P S := by
  obtain ⟨sm, hsm⟩ := zf_sing m; obtain ⟨P₁, hP₁⟩ := zf_prod sm C
  obtain ⟨_, _, S', hS'⟩ := zf_disjointSum P₁ Pm
  have hs' := (succM_iff m s).mp hs; have hsm' := (singM_iff m sm).mp hsm
  have h1 := zf_prod_add_disjointSum
    (fun z ↦ (hs' z).trans (or_comm.trans (or_congr_left (hsm' z).symm)))
    (fun z hz hzm ↦ zf_mem_irrefl m (((hsm' z).mp hz) ▸ hzm)) hP hP₁ hPm hS'
  exact zf_bij_trans h1 (zf_disjointSum_congr (zf_prod_sing_equin hsm hP₁) (zf_bij_refl Pm) hS' hS)

private lemma zf_prod_sdiff_sing {u X Y C PX PY z0 z1 S : M} (hu : RelMem u X)
    (hY : ∀ z : M, RelMem z Y ↔ RelMem z X ∧ z ≠ u) (hPX : ProdM X C PX)
    (hPY : ProdM Y C PY) (hS : DisjointSumM PY C z0 z1 S) : EquinM PX S := by
  obtain ⟨su, hsu⟩ := zf_sing u; have hsu' := (singM_iff u su).mp hsu
  obtain ⟨Psu, hPsu⟩ := zf_prod su C; obtain ⟨_, _, S', hS'⟩ := zf_disjointSum PY Psu
  have hcov : ∀ z : M, RelMem z X ↔ RelMem z Y ∨ RelMem z su := fun z ↦ by
    rw [hY, hsu']; refine ⟨fun hx ↦ ?_, fun h ↦ h.elim And.left (· ▸ hu)⟩
    · by_cases h : z = u
      · exact .inr h
      · exact .inl ⟨hx, h⟩
  exact zf_bij_trans (zf_prod_add_disjointSum hcov (fun z hz1 hz2 ↦ ((hY z).mp hz1).2
    ((hsu' z).mp hz2)) hPX hPY hPsu hS')
    (zf_disjointSum_congr (zf_bij_refl PY) (zf_prod_sing_equin hsu hPsu) hS' hS)

end Builders

/-! ### 2. Internal Swallowing (`SwallowsM`) and Hilbert's Hotel -/

section Swallows
variable {M : Type*} [Language.setTheory.Structure M]

/-- Internal swallowing predicate: `A ⊕ B ↪ B` inside `M`. -/
@[expose] def SwallowsM (A B : M) : Prop :=
  ∃ z0 z1 S f : M, DisjointSumM A B z0 z1 S ∧ InjM S B f

/-- Definitional unfolding of `SwallowsM`. -/
theorem swallowsM_def (A B : M) :
    SwallowsM A B = (∃ z0 z1 S f : M, DisjointSumM A B z0 z1 S ∧ InjM S B f) := by rfl

/-- Logical equivalence unfolding `SwallowsM`. -/
@[simp] theorem swallowsM_iff (A B : M) :
    SwallowsM A B ↔ ∃ z0 z1 S f : M, DisjointSumM A B z0 z1 S ∧ InjM S B f := by rfl

end Swallows

section SwallowsLaws
variable {M : Type*} [Language.setTheory.Structure M] [hM : M ⊨ zfTheory]

/-- Empty set is swallowed by any set. -/
theorem zf_swallows_empty {e B : M} (he : EmptyM e) : SwallowsM e B := by
  obtain ⟨z0, z1, S, hS⟩ := zf_disjointSum e B
  obtain ⟨f, hf⟩ := (equinM_iff S B).mp (zf_disjointSum_empty_left he hS)
  exact ⟨z0, z1, S, f, hS, hf.injM⟩

/-- Left monotonicity of `SwallowsM` along internal injections. -/
theorem zf_swallows_mono_left {A₁ A₂ B f : M} (h : SwallowsM A₂ B) (hf : InjM A₁ A₂ f) :
    SwallowsM A₁ B := by
  obtain ⟨z0, z1, S₂, g, hS₂, hg⟩ := h; obtain ⟨w0, w1, S₁, hS₁⟩ := zf_disjointSum A₁ B
  obtain ⟨_, hidB⟩ := (equinM_iff B B).mp (zf_bij_refl B)
  obtain ⟨_, hhmap⟩ := zf_inj_disjointSum_map hf hidB.injM hS₁ hS₂
  obtain ⟨k, hk, _⟩ := zf_inj_comp hhmap hg; exact ⟨w0, w1, S₁, k, hS₁, hk⟩

private def isIterSeqFormula : BF 7 := isFuncOnFormula.substBound ![&0, &1, &6] ⊓
  bdExMem (&1) (hp (&2) (&5) (&7) ⊓ hp (&6) (&4) (&7)) ⊓
  bdAllMem (&0) (bdAllMem (&0) (isSuccFormula.substBound ![&7, &8] ⟹
    bdAllMem (&1) (bdAllMem (&1)
      ((hp (&6) (&7) (&9) ⊓ hp (&3) (&9) (&10)) ⟹ hp (&6) (&8) (&10)))))

private def IsIterSeqM (ω D g0 stepf e₀ a F : M) : Prop :=
  FuncOnM ω D F ∧ (∃ d₀ : M, RelMem d₀ D ∧ HasPairM g0 a d₀ ∧ HasPairM F e₀ d₀) ∧
  ∀ m : M, RelMem m ω → ∀ s : M, RelMem s ω → SuccM m s →
    ∀ d : M, RelMem d D → ∀ d' : M, RelMem d' D →
      HasPairM F m d → HasPairM stepf d d' → HasPairM F s d'

omit hM in
private lemma realize_isIterSeqFormula (ω D g0 stepf e₀ a F : M) :
    isIterSeqFormula.Realize Empty.elim ![ω, D, g0, stepf, e₀, a, F] ↔
      IsIterSeqM ω D g0 stepf e₀ a F := by
  simp only [isIterSeqFormula, IsIterSeqM, BoundedFormula.realize_inf, realize_bdExMem,
    realize_bdAllMem, BoundedFormula.realize_imp, rhp, rsubst, comp_vecCons, comp_vecEmpty,
    realize_isFuncOnFormula_iff, realize_isSuccFormula_iff, succM_iff, fin_snoc_empty,
    fin_snoc_cons, rbvar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    ← relMem_iff, and_assoc, and_imp]

private lemma zf_omega_iter_family {A ω D P g0 stepf : M} (hω : OmegaM ω) (hP : ProdM A ω P)
    (hg0 : FuncOnM A D g0) (hstep : FuncOnM D D stepf) :
    ∃ G : M, FuncOnM P D G ∧
      (∀ e a p d : M, EmptyM e → RelMem a A → PairM a e p → RelMem d D →
        (HasPairM G p d ↔ HasPairM g0 a d)) ∧
      (∀ a m s pm ps d d' : M, RelMem a A → IsFiniteOrdinalM m → SuccM m s →
        PairM a m pm → PairM a s ps → RelMem d D → RelMem d' D →
        HasPairM G pm d → HasPairM stepf d d' → HasPairM G ps d') := by
  have hω' := (omegaM_iff ω).mp hω; have hP' := (prodM_iff A ω P).mp hP
  have hg0' := (funcOnM_iff A D g0).mp hg0; have hstep' := (funcOnM_iff D D stepf).mp hstep
  obtain ⟨e₀, he₀⟩ := zf_empty (M := M); obtain ⟨Q, hQ⟩ := zf_prod ω D
  have hQ' := (prodM_iff ω D Q).mp hQ; obtain ⟨𝒫Q, h𝒫Q⟩ := zf_powerset Q
  rw [powersetM_iff] at h𝒫Q
  have hex (a : M) (ha : RelMem a A) :
      ∃ F : M, RelMem F 𝒫Q ∧ IsIterSeqM ω D g0 stepf e₀ a F := by
    obtain ⟨d₀, hd₀, hg0a⟩ := hg0'.2.1 a ha; obtain ⟨F, hF, hFe, hFs⟩ := zf_omega_iter hω hd₀ hstep
    exact ⟨F, (h𝒫Q F).mpr fun q hq ↦ let ⟨m, hm, d, hd, hqm⟩ := ((funcOnM_iff ω D F).mp hF).1 q hq
      relMem_of_hasPair (hQ'.1 m hm d hd) hqm, hF, ⟨d₀, hd₀, hg0a, hFe e₀ he₀⟩,
      fun m hm s _ hms d hd d' hd' hFm hsd ↦ hFs m s d d' ((hω' m).mp hm) hms hd hd' hFm hsd⟩
  have huniq {a F₁ F₂ : M} (ha : RelMem a A)
      (h1 : IsIterSeqM ω D g0 stepf e₀ a F₁) (h2 : IsIterSeqM ω D g0 stepf e₀ a F₂) : F₁ = F₂ := by
    have hF₁ := (funcOnM_iff ω D F₁).mp h1.1; have hF₂ := (funcOnM_iff ω D F₂).mp h2.1
    let φA : BF 5 := memFormula (&4) (&0) ⟹
      bdAllMem (&1) (bdAllMem (&1) ((hp (&2) (&4) (&5) ⊓ hp (&3) (&4) (&6)) ⟹ (&5 =' &6)))
    have hφA (m : M) : φA.Realize Empty.elim ![ω, D, F₁, F₂, m] ↔ RelMem m ω →
        ∀ d₁ : M, RelMem d₁ D → ∀ d₂ : M, RelMem d₂ D →
          HasPairM F₁ m d₁ → HasPairM F₂ m d₂ → d₁ = d₂ := by
      simp only [φA, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
        BoundedFormula.realize_bdEqual, realize_bdAllMem, realize_memFormula, rhp, fin_snoc_empty,
        fin_snoc_cons, rbvar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        ← relMem_iff, and_imp]
    have hagree := zf_omega_induction φA ![ω, D, F₁, F₂]
      (fun e he ↦ by
        rw [fin_snoc_cons, fin_snoc_cons, fin_snoc_cons, fin_snoc_cons, fin_snoc_empty]
        refine (hφA e).mpr fun heω d₁ hd₁ d₂ hd₂ h1e h2e ↦ ?_
        obtain ⟨d₀₁, hd₀₁, hg1, hF1e⟩ := h1.2.1; obtain ⟨d₀₂, hd₀₂, hg2, hF2e⟩ := h2.2.1
        obtain rfl : e = e₀ := zf_empty_uniq he he₀
        have hd₀ : d₀₁ = d₀₂ := hg0'.2.2 a ha d₀₁ hd₀₁ d₀₂ hd₀₂ hg1 hg2
        exact (hF₁.2.2 e heω d₁ hd₁ d₀₁ hd₀₁ h1e hF1e).trans
          (hd₀ ▸ (hF₂.2.2 e heω d₂ hd₂ d₀₂ hd₀₂ h2e hF2e).symm))
      (fun m' s' hm' hms' ih ↦ by
        rw [fin_snoc_cons, fin_snoc_cons, fin_snoc_cons, fin_snoc_cons, fin_snoc_empty] at ih ⊢
        refine (hφA s').mpr fun hsω d₁ hd₁ d₂ hd₂ h1s h2s ↦ ?_
        have hmω : RelMem m' ω := (hω' m').mpr hm'
        obtain ⟨dm₁, hdm₁, hF1m⟩ := hF₁.2.1 m' hmω; obtain ⟨dm₂, hdm₂, hF2m⟩ := hF₂.2.1 m' hmω
        have hdm := (hφA m').mp ih hmω dm₁ hdm₁ dm₂ hdm₂ hF1m hF2m
        obtain ⟨d', hd', hsd'⟩ := hstep'.2.1 dm₁ hdm₁
        exact (hF₁.2.2 s' hsω d₁ hd₁ d' hd' h1s
          (h1.2.2 m' hmω s' hsω hms' dm₁ hdm₁ d' hd' hF1m hsd')).trans
          (hF₂.2.2 s' hsω d₂ hd₂ d' hd' h2s
            (h2.2.2 m' hmω s' hsω hms' dm₂ hdm₂ d' hd' hF2m (hdm ▸ hsd'))).symm)
    refine zf_ext fun q ↦ ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩
    · obtain ⟨m, hm, d₁, hd₁, hqm⟩ := hF₁.1 q hq; obtain ⟨d₂, hd₂, hF2m⟩ := hF₂.2.1 m hm
      rw [(hφA m).mp (by
        have := hagree m ((hω' m).mp hm)
        simpa only [fin_snoc_cons, fin_snoc_empty] using this) hm d₁ hd₁ d₂ hd₂
        ((hasPairM_iff F₁ m d₁).mpr ⟨q, hq, hqm⟩) hF2m] at hqm
      exact relMem_of_hasPair hF2m hqm
    · obtain ⟨m, hm, d₂, hd₂, hqm⟩ := hF₂.1 q hq; obtain ⟨d₁, hd₁, hF1m⟩ := hF₁.2.1 m hm
      rw [← (hφA m).mp (by
        have := hagree m ((hω' m).mp hm)
        simpa only [fin_snoc_cons, fin_snoc_empty] using this) hm d₁ hd₁ d₂ hd₂
        hF1m ((hasPairM_iff F₂ m d₂).mpr ⟨q, hq, hqm⟩)] at hqm
      exact relMem_of_hasPair hF1m hqm
  let ψ : BF 9 := bdExMem (&0) (bdExMem (&1) (kp (&9) (&10) (&7) ⊓
    bdExMem (&6) (isIterSeqFormula.substBound ![&1, &2, &3, &4, &5, &9, &11] ⊓
      hp (&11) (&10) (&8))))
  have hψ (x y : M) : ψ.Realize Empty.elim (Fin.snoc (Fin.snoc ![A, ω, D, g0, stepf, e₀, 𝒫Q] x) y) ↔
      ∃ a : M, RelMem a A ∧ ∃ m : M, RelMem m ω ∧ PairM a m x ∧
        ∃ F : M, RelMem F 𝒫Q ∧ IsIterSeqM ω D g0 stepf e₀ a F ∧ HasPairM F m y := by
    simp only [ψ, realize_bdExMem, BoundedFormula.realize_inf, rkp, rhp, rsubst, comp_vecCons,
      comp_vecEmpty, fin_snoc_empty, fin_snoc_cons, rbvar, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, realize_isIterSeqFormula, ← relMem_iff]
  obtain ⟨G, hG, hGhas⟩ := zf_func_of_unique ψ ![A, ω, D, g0, stepf, e₀, 𝒫Q] P D fun x hx ↦ by
    obtain ⟨a, ha, m, hm, hpx⟩ := hP'.2 x hx; obtain ⟨F, hF𝒫, hFseq⟩ := hex a ha
    have hF' := (funcOnM_iff ω D F).mp hFseq.1; obtain ⟨y, hy, hFmy⟩ := hF'.2.1 m hm
    refine ⟨y, ⟨hy, (hψ x y).mpr ⟨a, ha, m, hm, hpx, F, hF𝒫, hFseq, hFmy⟩⟩, fun y' ⟨hy', hψy'⟩ ↦ ?_⟩
    obtain ⟨a', ha', m', _, hpx', F', _, hF'seq, hF'my⟩ := (hψ x y').mp hψy'
    obtain ⟨rfl, rfl⟩ := zf_pair_inj hpx hpx'; obtain rfl := huniq ha' hFseq hF'seq
    exact hF'.2.2 m hm y' hy' y hy hF'my hFmy
  refine ⟨G, hG, fun e a p d he ha hpe hd ↦ ?_,
    fun a m s pm ps d d' ha hm hms hpm hps hd hd' hGm hsd ↦ ?_⟩
  · have heω : RelMem e ω := (hω' e).mpr (isFiniteOrdinal_of_nat ((natM_zero_iff e).mpr he))
    rw [hGhas p d (relMem_of_hasPair (hP'.1 a ha e heω) hpe) hd, hψ p d]
    obtain rfl : e = e₀ := zf_empty_uniq he he₀
    obtain ⟨F, hF𝒫, hFseq⟩ := hex a ha; obtain ⟨d₀, hd₀, hg0a, hFe⟩ := hFseq.2.1
    refine ⟨fun ⟨a', ha', _, _, hpe', F', _, hF'seq, hF'e⟩ ↦ ?_, fun hg ↦
      ⟨a, ha, e, heω, hpe, F, hF𝒫, hFseq, (hg0'.2.2 a ha d hd d₀ hd₀ hg hg0a).symm ▸ hFe⟩⟩
    obtain ⟨rfl, rfl⟩ := zf_pair_inj hpe hpe'; obtain rfl := huniq ha' hFseq hF'seq
    exact ((funcOnM_iff ω D F).mp hFseq.1).2.2 e heω d hd d₀ hd₀ hF'e hFe ▸ hg0a
  · have hmω := (hω' m).mpr hm; have hsω := (hω' s).mpr (zf_omega_succ_fin hm hms)
    obtain ⟨a', _, m', _, hpm', F, hF𝒫, hFseq, hFm⟩ :=
      (hψ pm d).mp ((hGhas pm d (relMem_of_hasPair (hP'.1 a ha m hmω) hpm) hd).mp hGm)
    obtain ⟨rfl, rfl⟩ := zf_pair_inj hpm hpm'
    exact (hGhas ps d' (relMem_of_hasPair (hP'.1 a ha s hsω) hps) hd').mpr ((hψ ps d').mpr
      ⟨a, ha, s, hsω, hps, F, hF𝒫, hFseq, hFseq.2.2 m hmω s hsω hms d hd d' hd' hFm hsd⟩)

private def isNextImageFormula : BF 4 := bdExMem (&0) (hp (&1) (&4) (&2) ⊓
  ∃' ∃' ∃' (kp (&5) (&6) (&4) ⊓ isSuccFormula.substBound ![&6, &7] ⊓
    bdExMem (&0) (kp (&5) (&7) (&8) ⊓ hp (&1) (&8) (&3))))

private lemma zf_swallows_of_prod_omega {A B ω P : M} (hω : OmegaM ω) (hP : ProdM A ω P)
    (hφex : ∃ f : M, InjM P B f) : SwallowsM A B := by
  have hω' := (omegaM_iff ω).mp hω; have hP' := (prodM_iff A ω P).mp hP
  obtain ⟨e₀, he₀⟩ := zf_empty (M := M); obtain ⟨φ, hφ⟩ := hφex
  have he₀Fin := isFiniteOrdinal_of_nat ((natM_zero_iff e₀).mpr he₀)
  have hφ' := (injM_iff P B φ).mp hφ; have hφF := (funcOnM_iff P B φ).mp hφ'.1
  obtain ⟨z0, z1, S, hS⟩ := zf_disjointSum A B; have hS' := (disjointSumM_iff A B z0 z1 S).mp hS
  have hnext (b y : M) : isNextImageFormula.Realize Empty.elim ![P, φ, b, y] ↔
      ∃ p : M, RelMem p P ∧ HasPairM φ p b ∧ ∃ a m s : M, PairM a m p ∧ SuccM m s ∧
        ∃ p' : M, RelMem p' P ∧ PairM a s p' ∧ HasPairM φ p' y := by
    simp only [isNextImageFormula, realize_bdExMem, BoundedFormula.realize_inf,
      BoundedFormula.realize_ex, rkp, rhp, rsubst, comp_vecCons, comp_vecEmpty,
      realize_isSuccFormula_iff, succM_iff, fin_snoc_empty, fin_snoc_cons, rbvar,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← relMem_iff, and_assoc]
  let ψ : BF 7 :=
    (∃' (kp (&2) (&7) (&5) ⊓ bdExMem (&0) (kp (&7) (&4) (&8) ⊓ hp (&1) (&8) (&6)))) ⊔
    (∃' (kp (&3) (&7) (&5) ⊓ (isNextImageFormula.substBound ![&0, &1, &7, &6] ⊔
      ((∼(bdExMem (&0) (hp (&1) (&8) (&7)))) ⊓ (&6 =' &7)))))
  have hψ (x y : M) : ψ.Realize Empty.elim (Fin.snoc (Fin.snoc ![P, φ, z0, z1, e₀] x) y) ↔
      (∃ a : M, PairM z0 a x ∧ ∃ p : M, RelMem p P ∧ PairM a e₀ p ∧ HasPairM φ p y) ∨
      (∃ b : M, PairM z1 b x ∧ ((∃ p : M, RelMem p P ∧ HasPairM φ p b ∧
        ∃ a m s : M, PairM a m p ∧ SuccM m s ∧ ∃ p' : M, RelMem p' P ∧ PairM a s p' ∧
          HasPairM φ p' y) ∨
          ((¬ ∃ p : M, RelMem p P ∧ HasPairM φ p b) ∧ y = b))) := by
    simp only [ψ, BoundedFormula.realize_sup, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, realize_bdExMem, rkp, rhp, rsubst,
      comp_vecCons, comp_vecEmpty, fin_snoc_empty, fin_snoc_cons, rbvar, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hnext, ← relMem_iff]
  suffices ∃ g : M, InjM S B g from let ⟨g, hg⟩ := this; ⟨z0, z1, S, g, hS, hg⟩
  refine zf_inj_of_unique ψ ![P, φ, z0, z1, e₀] S B (fun x hx ↦ ?_)
    (fun x₁ x₂ y hx₁ hx₂ hb h1' h2' ↦ ?_)
  · rcases (hS'.2.2.2 x).mp hx with ⟨a, ha, hpx⟩ | ⟨b, hb, hpx⟩
    · obtain ⟨p, hp⟩ := zf_pair a e₀
      have hpP := relMem_of_hasPair (hP'.1 a ha e₀ ((hω' e₀).mpr he₀Fin)) hp
      obtain ⟨y, hy, hφy⟩ := hφF.2.1 p hpP
      refine ⟨y, ⟨hy, (hψ x y).mpr (.inl ⟨a, hpx, p, hpP, hp, hφy⟩)⟩, fun y' ⟨hy', hψy'⟩ ↦ ?_⟩
      rcases (hψ x y').mp hψy' with ⟨_, hpx', p', _, hp', hφy'⟩ | ⟨_, hpx', _⟩
      · obtain rfl := (zf_pair_inj hpx hpx').2; obtain rfl := zf_pair_uniq hp hp'
        exact hφF.2.2 p hpP y' hy' y hy hφy' hφy
      · exact (hS'.2.2.1 (zf_pair_inj hpx hpx').1).elim
    · by_cases hex : ∃ p : M, RelMem p P ∧ HasPairM φ p b
      · obtain ⟨p, hpP, hφpb⟩ := hex; obtain ⟨a, ha, m, hm, hpa⟩ := hP'.2 p hpP
        obtain ⟨s, hs⟩ := zf_succ m; have hsω := (hω' s).mpr (zf_omega_succ_fin ((hω' m).mp hm) hs)
        obtain ⟨p', hp'⟩ := zf_pair a s; have hp'P := relMem_of_hasPair (hP'.1 a ha s hsω) hp'
        obtain ⟨y, hy, hφy⟩ := hφF.2.1 p' hp'P
        refine ⟨y, ⟨hy, (hψ x y).mpr (.inr ⟨b, hpx, .inl ⟨p, hpP, hφpb, a, m, s, hpa, hs,
          p', hp'P, hp', hφy⟩⟩)⟩, fun y' ⟨hy', hψy'⟩ ↦ ?_⟩
        rcases (hψ x y').mp hψy' with ⟨_, hpx', _⟩ | ⟨_, hpx', hbr⟩
        · exact (hS'.2.2.1 (zf_pair_inj hpx' hpx).1).elim
        · obtain rfl := (zf_pair_inj hpx hpx').2
          rcases hbr with ⟨p₂, hp₂P, hφp₂, a₂, m₂, s₂, hpa₂, hs₂, p₂', _, hp₂', hφy'⟩ | ⟨hno, _⟩
          · obtain rfl := hφ'.2 p₂ hp₂P p hpP b hb hφp₂ hφpb
            obtain ⟨rfl, rfl⟩ := zf_pair_inj hpa hpa₂
            have hsEq := zf_ext fun z ↦
              ((succM_iff m s₂).mp hs₂ z).trans ((succM_iff m s).mp hs z).symm
            obtain rfl := zf_pair_uniq hp' (hsEq ▸ hp₂')
            exact hφF.2.2 p' hp'P y' hy' y hy hφy' hφy
          · exact (hno ⟨p, hpP, hφpb⟩).elim
      · refine ⟨b, ⟨hb, (hψ x b).mpr (.inr ⟨b, hpx, .inr ⟨hex, rfl⟩⟩)⟩, fun y' ⟨_, hψy'⟩ ↦ ?_⟩
        rcases (hψ x y').mp hψy' with ⟨_, hpx', _⟩ | ⟨_, hpx', hbr⟩
        · exact (hS'.2.2.1 (zf_pair_inj hpx' hpx).1).elim
        · obtain rfl := (zf_pair_inj hpx hpx').2
          rcases hbr with ⟨p, hpP, hφpb, _⟩ | ⟨_, rfl⟩
          · exact (hex ⟨p, hpP, hφpb⟩).elim
          · rfl
  · rcases (hψ x₁ y).mp h1' with ⟨a₁, hx₁', p₁, hp₁P, hp₁, hφ₁⟩ | ⟨b₁, hx₁', hbr₁⟩ <;>
      rcases (hψ x₂ y).mp h2' with ⟨a₂, hx₂', p₂, hp₂P, hp₂, hφ₂⟩ | ⟨b₂, hx₂', hbr₂⟩
    · obtain rfl := hφ'.2 p₁ hp₁P p₂ hp₂P y hb hφ₁ hφ₂; obtain rfl := (zf_pair_inj hp₁ hp₂).1
      exact zf_pair_uniq hx₁' hx₂'
    · rcases hbr₂ with ⟨_, _, _, a₂, m₂, s₂, _, hs₂, p₂', hp₂'P, hp₂', hφ₂⟩ | ⟨hno, rfl⟩
      · obtain rfl := hφ'.2 p₁ hp₁P p₂' hp₂'P y hb hφ₁ hφ₂; have hsEq := (zf_pair_inj hp₁ hp₂').2
        exact ((emptyM_iff e₀).mp he₀ m₂
          (((succM_iff m₂ e₀).mp (hsEq ▸ hs₂) m₂).mpr (.inr rfl))).elim
      · exact (hno ⟨p₁, hp₁P, hφ₁⟩).elim
    · rcases hbr₁ with ⟨_, _, _, a₁, m₁, s₁, _, hs₁, p₁', hp₁'P, hp₁', hφ₁⟩ | ⟨hno, rfl⟩
      · obtain rfl := hφ'.2 p₁' hp₁'P p₂ hp₂P y hb hφ₁ hφ₂; have hsEq := (zf_pair_inj hp₁' hp₂).2
        exact ((emptyM_iff e₀).mp he₀ m₁
          (((succM_iff m₁ e₀).mp (hsEq ▸ hs₁) m₁).mpr (.inr rfl))).elim
      · exact (hno ⟨p₂, hp₂P, hφ₂⟩).elim
    · rcases hbr₁ with ⟨p₁, hp₁P, hφ₁b, a₁, m₁, s₁, hpa₁, hs₁, p₁', hp₁'P, hp₁', hφ₁⟩ |
          ⟨hno₁, rfl⟩ <;>
        rcases hbr₂ with ⟨p₂, hp₂P, hφ₂b, a₂, m₂, s₂, hpa₂, hs₂, p₂', hp₂'P, hp₂', hφ₂⟩ |
          ⟨hno₂, hEq₂⟩
      · rcases (hS'.2.2.2 x₁).mp hx₁ with ⟨_, _, hq⟩ | ⟨b₁', hb₁', hq⟩
        · exact (hS'.2.2.1 (zf_pair_inj hq hx₁').1).elim
        rcases (hS'.2.2.2 x₂).mp hx₂ with ⟨_, _, hq'⟩ | ⟨b₂', hb₂', hq'⟩
        · exact (hS'.2.2.1 (zf_pair_inj hq' hx₂').1).elim
        obtain rfl := (zf_pair_inj hx₁' hq).2; obtain rfl := (zf_pair_inj hx₂' hq').2
        obtain rfl := hφ'.2 p₁' hp₁'P p₂' hp₂'P y hb hφ₁ hφ₂
        obtain ⟨rfl, hsEq⟩ := zf_pair_inj hp₁' hp₂'
        obtain rfl := zf_omega_succ_inj hs₁ (hsEq ▸ hs₂); obtain rfl := zf_pair_uniq hpa₁ hpa₂
        obtain rfl := hφF.2.2 p₁ hp₁P b₁ hb₁' b₂ hb₂' hφ₁b hφ₂b; exact zf_pair_uniq hx₁' hx₂'
      · exact (hno₂ ⟨p₁', hp₁'P, hEq₂ ▸ hφ₁⟩).elim
      · exact (hno₁ ⟨p₂', hp₂'P, hφ₂⟩).elim
      · exact zf_pair_uniq hx₁' (hEq₂ ▸ hx₂')

private def allBelowInCFormula : BF 6 := bdAllMem (&5) (bdExMem (&1)
  (∃' ∃' (kp (&4) (&6) (&8) ⊓ kp (&2) (&7) (&9) ⊓ hp (&3) (&8) (&9))))

omit hM in
private lemma realize_allBelowInCFormula (P C w1 G a k : M) :
    allBelowInCFormula.Realize Empty.elim ![P, C, w1, G, a, k] ↔
      ∀ j : M, RelMem j k →
        ∃ c : M, RelMem c C ∧ ∃ p q : M, PairM a j p ∧ PairM w1 c q ∧ HasPairM G p q := by
  simp only [allBelowInCFormula, realize_bdAllMem, realize_bdExMem, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, rkp, rhp, fin_snoc_empty, fin_snoc_cons, rbvar,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← relMem_iff, and_assoc]

private lemma zf_sum_cancel_right_prod {A C z0 z1 SAC B w0 w1 SBC f ω : M}
    (hSAC : DisjointSumM A C z0 z1 SAC) (hSBC : DisjointSumM B C w0 w1 SBC)
    (hf : InjM SAC SBC f) (hω : OmegaM ω) :
    ∃ A₀ A₁ P₀ g₀ g₁ : M, SubsetM A₀ A ∧ (∀ z : M, RelMem z A₁ ↔ RelMem z A ∧ ¬ RelMem z A₀) ∧
      ProdM A₀ ω P₀ ∧ InjM P₀ C g₀ ∧ InjM A₁ B g₁ := by
  have h1 := (disjointSumM_iff A C z0 z1 SAC).mp hSAC
  have h2 := (disjointSumM_iff B C w0 w1 SBC).mp hSBC
  have hf' := (injM_iff SAC SBC f).mp hf; have hfF := (funcOnM_iff SAC SBC f).mp hf'.1
  have hω' := (omegaM_iff ω).mp hω; obtain ⟨P, hP⟩ := zf_prod A ω; have hP' :=
    (prodM_iff A ω P).mp hP
  let φ0 : BF 4 := ∃' (kp (&1) (&2) (&4) ⊓ hp (&0) (&4) (&3))
  have hφ0 (z a b : M) : φ0.Realize Empty.elim (Fin.snoc (Fin.snoc ![f, z] a) b) ↔
      ∃ p : M, PairM z a p ∧ HasPairM f p b := by
    simp only [φ0, BoundedFormula.realize_ex, BoundedFormula.realize_inf, rkp, rhp, fin_snoc_empty,
      fin_snoc_cons, rbvar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  obtain ⟨g0, hg0, hg0_has⟩ := zf_func_of_unique φ0 ![f, z0] A SBC fun a ha ↦ by
    obtain ⟨p, hp⟩ := zf_pair z0 a; have hpS := (h1.2.2.2 p).mpr (.inl ⟨a, ha, hp⟩)
    obtain ⟨y, hy, hfp⟩ := hfF.2.1 p hpS
    refine ⟨y, ⟨hy, (hφ0 z0 a y).mpr ⟨p, hp, hfp⟩⟩, fun y' ⟨hy', hφy'⟩ ↦ ?_⟩
    obtain ⟨p', hp', hfp'⟩ := (hφ0 z0 a y').mp hφy'; obtain rfl := zf_pair_uniq hp hp'
    exact hfF.2.2 p hpS y' hy' y hy hfp' hfp
  let φs : BF 6 := (∃' (kp (&2) (&6) (&4) ⊓ (&5 =' &4))) ⊔
    (∃' ∃' (kp (&3) (&6) (&4) ⊓ kp (&1) (&6) (&7) ⊓ hp (&0) (&7) (&5)))
  have hφs (x y : M) : φs.Realize Empty.elim (Fin.snoc (Fin.snoc ![f, z1, w0, w1] x) y) ↔
      (∃ b : M, PairM w0 b x ∧ y = x) ∨
      (∃ c p : M, PairM w1 c x ∧ PairM z1 c p ∧ HasPairM f p y) := by
    simp only [φs, BoundedFormula.realize_sup, BoundedFormula.realize_ex,
      BoundedFormula.realize_inf,
      BoundedFormula.realize_bdEqual, rkp, rhp, fin_snoc_empty, fin_snoc_cons, rbvar,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, and_assoc]
  obtain ⟨stepf, hstep, hstep_has⟩ := zf_func_of_unique φs ![f, z1, w0, w1] SBC SBC fun x hx ↦ by
    rcases (h2.2.2.2 x).mp hx with ⟨b, _, hpx⟩ | ⟨c, hc, hpx⟩
    · refine ⟨x, ⟨hx, (hφs x x).mpr (.inl ⟨b, hpx, rfl⟩)⟩, fun y' ⟨_, hy'⟩ ↦ ?_⟩
      rcases (hφs x y').mp hy' with ⟨_, _, rfl⟩ | ⟨_, _, hpx', _⟩
      · rfl
      · exact (h2.2.2.1 (zf_pair_inj hpx hpx').1).elim
    · obtain ⟨p, hp⟩ := zf_pair z1 c; have hpS := (h1.2.2.2 p).mpr (.inr ⟨c, hc, hp⟩)
      obtain ⟨y, hy, hfp⟩ := hfF.2.1 p hpS
      refine ⟨y, ⟨hy, (hφs x y).mpr (.inr ⟨c, p, hpx, hp, hfp⟩)⟩, fun y' ⟨hy', hψy'⟩ ↦ ?_⟩
      rcases (hφs x y').mp hψy' with ⟨_, hpx', _⟩ | ⟨_, p', hpx', hp', hfp'⟩
      · exact (h2.2.2.1 (zf_pair_inj hpx' hpx).1).elim
      · obtain rfl := (zf_pair_inj hpx hpx').2; obtain rfl := zf_pair_uniq hp hp'
        exact hfF.2.2 p hpS y' hy' y hy hfp' hfp
  obtain ⟨G, hG, hGbase, hGstep⟩ := zf_omega_iter_family hω hP hg0 hstep
  have hG' := (funcOnM_iff P SBC G).mp hG
  let φA₀ : BF 6 := bdAllMem (&0)
    (bdExMem (&2) (∃' ∃' (kp (&5) (&6) (&8) ⊓ kp (&3) (&7) (&9) ⊓ hp (&4) (&8) (&9))))
  obtain ⟨A₀, hA₀sub, hA₀⟩ := zf_subset_of_formula φA₀ ![ω, P, C, w1, G] A
  have hA₀' (a : M) : RelMem a A₀ ↔ RelMem a A ∧ ∀ k : M, RelMem k ω →
      ∃ c : M, RelMem c C ∧ ∃ p q : M, PairM a k p ∧ PairM w1 c q ∧ HasPairM G p q := by
    rw [hA₀ a]; simp only [φA₀, realize_bdAllMem, realize_bdExMem, BoundedFormula.realize_ex,
      BoundedFormula.realize_inf, rkp, rhp, fin_snoc_empty, fin_snoc_cons, rbvar,
      Matrix.cons_val_zero, Matrix.cons_val, ← relMem_iff, and_assoc]
  obtain ⟨A₁, hA₁⟩ := zf_sdiff A A₀
  let φI : BF 7 := memFormula (&6) (&0) ⟹ bdAllMem (&0) (∀' ∀' (bdAllMem (&1) (bdAllMem (&1)
    (bdAllMem (&5) ((kp (&8) (&6) (&10) ⊓ kp (&9) (&7) (&11) ⊓ hp (&4) (&10) (&12) ⊓
      hp (&4) (&11) (&12) ⊓ allBelowInCFormula.substBound ![&1, &2, &3, &4, &8, &6] ⊓
      allBelowInCFormula.substBound ![&1, &2, &3, &4, &9, &7]) ⟹ ((&8 =' &9) ⊓ (&6 =' &7)))))))
  have hφI (k₁ : M) : φI.Realize Empty.elim ![ω, P, C, w1, G, SBC, k₁] ↔ RelMem k₁ ω →
      ∀ k₂ : M, RelMem k₂ ω → ∀ a₁ a₂ p₁ : M, RelMem p₁ P → ∀ p₂ : M, RelMem p₂ P →
      ∀ y : M, RelMem y SBC → PairM a₁ k₁ p₁ → PairM a₂ k₂ p₂ → HasPairM G p₁ y → HasPairM G p₂ y →
        (∀ j : M, RelMem j k₁ →
          ∃ c : M, RelMem c C ∧ ∃ p q : M, PairM a₁ j p ∧ PairM w1 c q ∧ HasPairM G p q) →
        (∀ j : M, RelMem j k₂ →
          ∃ c : M, RelMem c C ∧ ∃ p q : M, PairM a₂ j p ∧ PairM w1 c q ∧ HasPairM G p q) →
        a₁ = a₂ ∧ k₁ = k₂ := by
    simp only [φI, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      BoundedFormula.realize_bdEqual, BoundedFormula.realize_all, realize_bdAllMem,
      realize_memFormula, rkp, rhp, rsubst, comp_vecCons, comp_vecEmpty, fin_snoc_empty,
      fin_snoc_cons, rbvar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      realize_allBelowInCFormula, ← relMem_iff, and_imp]
  have hback_ind :
      ∀ k₁ : M, IsFiniteOrdinalM k₁ →
        φI.Realize Empty.elim (Fin.snoc ![ω, P, C, w1, G, SBC] k₁) := by
    have base_match {a k p y : M} (haA : RelMem a A) (hk : EmptyM k) (hpk : PairM a k p)
        (hy : RelMem y SBC) (hG : HasPairM G p y) :
        ∃ q : M, RelMem q SAC ∧ PairM z0 a q ∧ HasPairM f q y := by
      obtain ⟨q, hq, hfq⟩ :=
        (hφ0 z0 a y).mp ((hg0_has a y haA hy).mp ((hGbase k a p y hk haA hpk hy).mp hG))
      exact ⟨q, (h1.2.2.2 q).mpr (.inl ⟨a, haA, hq⟩), hq, hfq⟩
    have step_match {a k m pm p c q p' y : M} (haA : RelMem a A) (hm : IsFiniteOrdinalM m)
        (hms : SuccM m k) (hpm : PairM a m pm) (hpk : PairM a k p) (hpP : RelMem p P)
        (hcC : RelMem c C) (hqm : PairM w1 c q) (hGm : HasPairM G pm q) (hp' : PairM z1 c p')
        (hy : RelMem y SBC) (hGy : HasPairM G p y) : RelMem p' SAC ∧ HasPairM f p' y := by
      have hp'S : RelMem p' SAC := (h1.2.2.2 p').mpr (.inr ⟨c, hcC, hp'⟩)
      have hqmS : RelMem q SBC := (h2.2.2.2 q).mpr (.inr ⟨c, hcC, hqm⟩)
      obtain ⟨y₁, hy₁, hfp'⟩ := hfF.2.1 p' hp'S
      have hst := (hstep_has q y₁ hqmS hy₁).mpr ((hφs q y₁).mpr (.inr ⟨c, p', hqm, hp', hfp'⟩))
      obtain rfl : y = y₁ := hG'.2.2 p hpP y hy y₁ hy₁ hGy
        (hGstep a m k pm p q y₁ haA hm hms hpm hpk hqmS hy₁ hGm hst)
      exact ⟨hp'S, hfp'⟩
    refine zf_omega_induction φI ![ω, P, C, w1, G, SBC] (fun e he ↦ ?_) (fun m₁ s₁ hm₁ hms₁ ih ↦ ?_)
    · rw [fin_snoc_cons, fin_snoc_cons, fin_snoc_cons, fin_snoc_cons, fin_snoc_cons, fin_snoc_cons,
        fin_snoc_empty]
      refine (hφI e).mpr fun _ k₂ hk₂ a₁ a₂ p₁ hp₁ p₂ hp₂ y hy hpk₁ hpk₂ hG₁ hG₂ _ hb₂ ↦ ?_
      obtain ⟨a₁', ha₁', _, _, hpk₁'⟩ := hP'.2 p₁ hp₁; obtain ⟨rfl, _⟩ := zf_pair_inj hpk₁ hpk₁'
      obtain ⟨a₂', ha₂', _, _, hpk₂'⟩ := hP'.2 p₂ hp₂; obtain ⟨rfl, _⟩ := zf_pair_inj hpk₂ hpk₂'
      obtain ⟨q₁, hq₁S, hq₁, hfq₁⟩ := base_match ha₁' he hpk₁ hy hG₁
      by_cases hk₂e : EmptyM k₂
      · obtain ⟨q₂, hq₂S, hq₂, hfq₂⟩ := base_match ha₂' hk₂e hpk₂ hy hG₂
        exact ⟨(zf_pair_inj hq₁ (hf'.2 q₁ hq₁S q₂ hq₂S y hy hfq₁ hfq₂ ▸ hq₂)).2,
          zf_empty_uniq he hk₂e⟩
      · obtain ⟨m₂, hm₂, hm₂s, hm₂lt⟩ := zf_omega_pred ((hω' k₂).mp hk₂) hk₂e
        obtain ⟨c₂, hc₂, pm₂, qm₂, hpm₂, hqm₂, hGm₂⟩ := hb₂ m₂ hm₂lt
        obtain ⟨p₂', hp₂'⟩ := zf_pair z1 c₂
        obtain ⟨hp₂'S, hfp₂'⟩ := step_match ha₂' hm₂ hm₂s hpm₂ hpk₂ hp₂ hc₂ hqm₂ hGm₂ hp₂' hy hG₂
        exact (h1.2.2.1 (zf_pair_inj hq₁ (hf'.2 q₁ hq₁S p₂' hp₂'S y hy hfq₁ hfp₂' ▸ hp₂')).1).elim
    · rw [fin_snoc_cons, fin_snoc_cons, fin_snoc_cons, fin_snoc_cons, fin_snoc_cons, fin_snoc_cons,
        fin_snoc_empty] at ih ⊢
      refine (hφI s₁).mpr fun _ k₂ hk₂ a₁ a₂ p₁ hp₁ p₂ hp₂ y hy hpk₁ hpk₂ hG₁ hG₂ hb₁ hb₂ ↦ ?_
      obtain ⟨a₁', ha₁', _, _, hpk₁'⟩ := hP'.2 p₁ hp₁; obtain ⟨rfl, _⟩ := zf_pair_inj hpk₁ hpk₁'
      obtain ⟨a₂', ha₂', _, _, hpk₂'⟩ := hP'.2 p₂ hp₂; obtain ⟨rfl, _⟩ := zf_pair_inj hpk₂ hpk₂'
      obtain ⟨c₁, hc₁, pm₁, qm₁, hpm₁, hqm₁, hGm₁⟩ :=
        hb₁ m₁ (((succM_iff m₁ s₁).mp hms₁ m₁).mpr (.inr rfl))
      obtain ⟨p₁', hp₁'⟩ := zf_pair z1 c₁
      obtain ⟨hp₁'S, hfp₁'⟩ := step_match ha₁' hm₁ hms₁ hpm₁ hpk₁ hp₁ hc₁ hqm₁ hGm₁ hp₁' hy hG₁
      by_cases hk₂e : EmptyM k₂
      · obtain ⟨q₂, hq₂S, hq₂, hfq₂⟩ := base_match ha₂' hk₂e hpk₂ hy hG₂
        exact (h1.2.2.1 (zf_pair_inj hq₂ (hf'.2 p₁' hp₁'S q₂ hq₂S y hy hfp₁' hfq₂ ▸ hp₁')).1).elim
      · obtain ⟨m₂, hm₂, hm₂s, hm₂lt⟩ := zf_omega_pred ((hω' k₂).mp hk₂) hk₂e
        obtain ⟨c₂, hc₂, pm₂, qm₂, hpm₂, hqm₂, hGm₂⟩ := hb₂ m₂ hm₂lt
        obtain ⟨p₂', hp₂'⟩ := zf_pair z1 c₂
        obtain ⟨hp₂'S, hfp₂'⟩ := step_match ha₂' hm₂ hm₂s hpm₂ hpk₂ hp₂ hc₂ hqm₂ hGm₂ hp₂' hy hG₂
        obtain rfl : c₁ = c₂ :=
          (zf_pair_inj hp₁' (hf'.2 p₁' hp₁'S p₂' hp₂'S y hy hfp₁' hfp₂' ▸ hp₂')).2
        obtain rfl : qm₁ = qm₂ := zf_pair_uniq hqm₁ hqm₂
        have hm₁ω := (hω' m₁).mpr hm₁; have hm₂ω := (hω' m₂).mpr hm₂
        obtain ⟨rfl, rfl⟩ := (hφI m₁).mp ih hm₁ω m₂ hm₂ω a₁ a₂
          pm₁ (relMem_of_hasPair (hP'.1 a₁ ha₁' m₁ hm₁ω) hpm₁)
          pm₂ (relMem_of_hasPair (hP'.1 a₂ ha₂' m₂ hm₂ω) hpm₂)
          qm₁ ((h2.2.2.2 qm₁).mpr (.inr ⟨c₁, hc₁, hqm₁⟩)) hpm₁ hpm₂ hGm₁ hGm₂
          (fun j hj ↦ hb₁ j (zf_omega_trans (zf_omega_succ_fin hm₁ hms₁)
            (((succM_iff m₁ s₁).mp hms₁ m₁).mpr (.inr rfl)) hj))
          (fun j hj ↦ hb₂ j (zf_omega_trans ((hω' k₂).mp hk₂) hm₂lt hj))
        exact ⟨rfl, zf_ext fun z ↦
          ((succM_iff m₁ s₁).mp hms₁ z).trans ((succM_iff m₁ k₂).mp hm₂s z).symm⟩
  obtain ⟨P₀, hP₀⟩ := zf_prod A₀ ω; have hP₀' := (prodM_iff A₀ ω P₀).mp hP₀
  let ψ0 : BF 4 := ∃' (kp (&0) (&3) (&4) ⊓ hp (&1) (&2) (&4))
  have hψ0 (x c : M) : ψ0.Realize Empty.elim (Fin.snoc (Fin.snoc ![w1, G] x) c) ↔
      ∃ q : M, PairM w1 c q ∧ HasPairM G x q := by
    simp only [ψ0, BoundedFormula.realize_ex, BoundedFormula.realize_inf, rkp, rhp, fin_snoc_empty,
      fin_snoc_cons, rbvar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  obtain ⟨g₀, hg₀⟩ := zf_inj_of_unique ψ0 ![w1, G] P₀ C (fun x hx ↦ by
    obtain ⟨a, ha₀, k, hk, hpx⟩ := hP₀'.2 x hx; obtain ⟨haA, hAk⟩ := (hA₀' a).mp ha₀
    obtain ⟨c, hc, p', q, hp', hq, hGp'q⟩ := hAk k hk; obtain rfl := zf_pair_uniq hpx hp'
    have hxP := relMem_of_hasPair (hP'.1 a haA k hk) hpx
    refine ⟨c, ⟨hc, (hψ0 x c).mpr ⟨q, hq, hGp'q⟩⟩, fun c' ⟨hc', hψc'⟩ ↦ ?_⟩
    obtain ⟨q', hq', hGxq'⟩ := (hψ0 x c').mp hψc'
    have hqEq := hG'.2.2 x hxP q' ((h2.2.2.2 q').mpr (.inr ⟨c', hc', hq'⟩))
      q ((h2.2.2.2 q).mpr (.inr ⟨c, hc, hq⟩)) hGxq' hGp'q
    exact (zf_pair_inj hq' (hqEq ▸ hq)).2) (fun x₁ x₂ c hx₁ hx₂ hc h1' h2' ↦ by
    obtain ⟨a₁, ha₁₀, k₁, hk₁, hpx₁⟩ := hP₀'.2 x₁ hx₁
    obtain ⟨a₂, ha₂₀, k₂, hk₂, hpx₂⟩ := hP₀'.2 x₂ hx₂
    obtain ⟨ha₁A, hAk₁⟩ := (hA₀' a₁).mp ha₁₀; obtain ⟨ha₂A, hAk₂⟩ := (hA₀' a₂).mp ha₂₀
    obtain ⟨q₁, hq₁, hGx₁⟩ := (hψ0 x₁ c).mp h1'; obtain ⟨q₂, hq₂, hGx₂⟩ := (hψ0 x₂ c).mp h2'
    obtain rfl : q₁ = q₂ := zf_pair_uniq hq₁ hq₂
    obtain ⟨rfl, rfl⟩ := (hφI k₁).mp (by
      have := hback_ind k₁ ((hω' k₁).mp hk₁)
      simpa only [fin_snoc_cons, fin_snoc_empty] using this) hk₁ k₂ hk₂ a₁ a₂
      x₁ (relMem_of_hasPair (hP'.1 a₁ ha₁A k₁ hk₁) hpx₁)
      x₂ (relMem_of_hasPair (hP'.1 a₂ ha₂A k₂ hk₂) hpx₂)
      q₁ ((h2.2.2.2 q₁).mpr (.inr ⟨c, hc, hq₁⟩)) hpx₁ hpx₂ hGx₁ hGx₂
      (fun j hj ↦ hAk₁ j ((hω' j).mpr (isFiniteOrdinal_mem ((hω' k₁).mp hk₁) hj)))
      (fun j hj ↦ hAk₂ j ((hω' j).mpr (isFiniteOrdinal_mem ((hω' k₂).mp hk₂) hj)))
    exact zf_pair_uniq hpx₁ hpx₂)
  let ψ1 : BF 8 := bdExMem (&0) (∃' ∃' (kp (&6) (&8) (&9) ⊓ kp (&4) (&7) (&10) ⊓
    hp (&5) (&9) (&10) ⊓ allBelowInCFormula.substBound ![&1, &2, &3, &5, &6, &8]))
  have hψ1 (a b : M) : ψ1.Realize Empty.elim (Fin.snoc (Fin.snoc ![ω, P, C, w1, w0, G] a) b) ↔
      ∃ k : M, RelMem k ω ∧ ∃ p q : M, PairM a k p ∧ PairM w0 b q ∧ HasPairM G p q ∧
        ∀ j : M, RelMem j k →
          ∃ c : M, RelMem c C ∧ ∃ p' q' : M, PairM a j p' ∧ PairM w1 c q' ∧ HasPairM G p' q' := by
    simp only [ψ1, realize_bdExMem, BoundedFormula.realize_ex, BoundedFormula.realize_inf, rkp, rhp,
      rsubst, comp_vecCons, comp_vecEmpty, fin_snoc_empty, fin_snoc_cons, rbvar,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, realize_allBelowInCFormula,
      ← relMem_iff, and_assoc]
  obtain ⟨g₁, hg₁⟩ := zf_inj_of_unique ψ1 ![ω, P, C, w1, w0, G] A₁ B (fun a ha₁ ↦ by
    obtain ⟨haA, hna₀⟩ := (hA₁ a).mp ha₁
    have hexk : ∃ k : M, RelMem k ω ∧ ¬ (∃ c : M, RelMem c C ∧
        ∃ p q : M, PairM a k p ∧ PairM w1 c q ∧ HasPairM G p q) := by
      by_contra hno; push Not at hno; exact hna₀ ((hA₀' a).mpr ⟨haA, hno⟩)
    let φK : BF 6 :=
      ∼(bdExMem (&2) (∃' ∃' (kp (&4) (&5) (&7) ⊓ kp (&3) (&6) (&8) ⊓ hp (&1) (&7) (&8))))
    obtain ⟨K, _, hK⟩ := zf_subset_of_formula φK ![P, G, C, w1, a] ω
    have hK' (k : M) : RelMem k K ↔ RelMem k ω ∧ ¬ (∃ c : M, RelMem c C ∧
        ∃ p q : M, PairM a k p ∧ PairM w1 c q ∧ HasPairM G p q) := by
      rw [hK k]; simp only [φK, BoundedFormula.realize_not, realize_bdExMem,
        BoundedFormula.realize_ex, BoundedFormula.realize_inf, rkp, rhp, fin_snoc_empty,
        fin_snoc_cons, rbvar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        ← relMem_iff, and_assoc]
    obtain ⟨k₀, hk₀K, hmin⟩ := zf_foundation ⟨hexk.choose, (hK' _).mpr hexk.choose_spec⟩
    obtain ⟨hk₀ω, hk₀nc⟩ := (hK' k₀).mp hk₀K
    obtain ⟨p₀, hp₀⟩ := zf_pair a k₀; have hp₀P := relMem_of_hasPair (hP'.1 a haA k₀ hk₀ω) hp₀
    obtain ⟨q₀, hq₀SBC, hGp₀⟩ := hG'.2.1 p₀ hp₀P
    obtain ⟨b, hbB, hq₀⟩ : ∃ b : M, RelMem b B ∧ PairM w0 b q₀ := by
      rcases (h2.2.2.2 q₀).mp hq₀SBC with h | ⟨c, hc, hq₀⟩
      · exact h
      · exact (hk₀nc ⟨c, hc, p₀, q₀, hp₀, hq₀, hGp₀⟩).elim
    have hbelow : ∀ j : M, RelMem j k₀ → ∃ c : M, RelMem c C ∧ ∃ p' q' : M,
        PairM a j p' ∧ PairM w1 c q' ∧ HasPairM G p' q' := fun j hj ↦ by
      by_contra hnj
      exact hmin j hj ((hK' j).mpr ⟨(hω' j).mpr (isFiniteOrdinal_mem ((hω' k₀).mp hk₀ω) hj), hnj⟩)
    refine ⟨b, ⟨hbB, (hψ1 a b).mpr ⟨k₀, hk₀ω, p₀, q₀, hp₀, hq₀, hGp₀, hbelow⟩⟩,
      fun b' ⟨hb', hψb'⟩ ↦ ?_⟩
    obtain ⟨k', hk'ω, p', q', hp', hq', hGp', hbelow'⟩ := (hψ1 a b').mp hψb'
    have hkEq : k' = k₀ := by
      have contra_C {k p q b₀ : M} (hk : RelMem k ω) (hp : PairM a k p) (hq : PairM w0 b₀ q)
          (hb₀ : RelMem b₀ B) (hGp : HasPairM G p q) (hcC : ∃ c : M, RelMem c C ∧
            ∃ p'' q'' : M, PairM a k p'' ∧ PairM w1 c q'' ∧ HasPairM G p'' q'') : False := by
        obtain ⟨c, hc, p'', q'', hp'', hq'', hGp''⟩ := hcC
        have hqEq := hG'.2.2 p (relMem_of_hasPair (hP'.1 a haA k hk) hp)
          q'' ((h2.2.2.2 q'').mpr (.inr ⟨c, hc, hq''⟩))
          q ((h2.2.2.2 q).mpr (.inl ⟨b₀, hb₀, hq⟩)) ((zf_pair_uniq hp'' hp) ▸ hGp'') hGp
        exact h2.2.2.1 (zf_pair_inj hq (hqEq ▸ hq'')).1
      rcases zf_omega_trichotomy ((hω' k').mp hk'ω) ((hω' k₀).mp hk₀ω) with hlt | hEq | hgt
      · exact (contra_C hk'ω hp' hq' hb' hGp' (hbelow k' hlt)).elim
      · exact hEq
      · exact (contra_C hk₀ω hp₀ hq₀ hbB hGp₀ (hbelow' k₀ hgt)).elim
    subst hkEq
    have hqEq := hG'.2.2 p₀ hp₀P q' ((h2.2.2.2 q').mpr (.inl ⟨b', hb', hq'⟩))
      q₀ ((h2.2.2.2 q₀).mpr (.inl ⟨b, hbB, hq₀⟩)) ((zf_pair_uniq hp' hp₀) ▸ hGp') hGp₀
    exact (zf_pair_inj hq' (hqEq ▸ hq₀)).2) (fun a₁ a₂ b ha₁ ha₂ hb h1' h2' ↦ by
    obtain ⟨k₁, hk₁ω, p₁, q₁, hp₁, hq₁, hGp₁, hb₁⟩ := (hψ1 a₁ b).mp h1'
    obtain ⟨k₂, hk₂ω, p₂, q₂, hp₂, hq₂, hGp₂, hb₂⟩ := (hψ1 a₂ b).mp h2'
    obtain rfl : q₁ = q₂ := zf_pair_uniq hq₁ hq₂
    exact ((hφI k₁).mp (by
      have := hback_ind k₁ ((hω' k₁).mp hk₁ω)
      simpa only [fin_snoc_cons, fin_snoc_empty] using this) hk₁ω k₂ hk₂ω a₁ a₂
      p₁ (relMem_of_hasPair (hP'.1 a₁ ((hA₁ a₁).mp ha₁).1 k₁ hk₁ω) hp₁)
      p₂ (relMem_of_hasPair (hP'.1 a₂ ((hA₁ a₂).mp ha₂).1 k₂ hk₂ω) hp₂)
      q₁ ((h2.2.2.2 q₁).mpr (.inl ⟨b, hb, hq₁⟩)) hp₁ hp₂ hGp₁ hGp₂ hb₁ hb₂).1)
  exact ⟨A₀, A₁, P₀, g₀, g₁, hA₀sub, hA₁, hP₀, hg₀, hg₁⟩

/-- Hilbert's Hotel characterization: `SwallowsM A B ↔ (∃ f, InjM (A × ω) B f)`. -/
theorem zf_swallows_iff_prod_omega {A B ω P : M} (hω : OmegaM ω) (hP : ProdM A ω P) :
    SwallowsM A B ↔ ∃ f : M, InjM P B f := by
  refine ⟨fun ⟨z0, z1, S, f, hS, hf⟩ ↦ ?_, zf_swallows_of_prod_omega hω hP⟩
  obtain ⟨e, he⟩ := zf_empty (M := M); obtain ⟨_, _, SeB, hSeB⟩ := zf_disjointSum e B
  obtain ⟨f', hf'⟩ := zf_inj_comp_right ⟨f, hf⟩ (zf_bij_symm (zf_disjointSum_empty_left he hSeB))
  obtain ⟨A₀, A₁, P₀, g₀, g₁, hA₀sub, hA₁, hP₀, hg₀, hg₁⟩ :=
    zf_sum_cancel_right_prod hS hSeB hf' hω
  have hA₀eq : A₀ = A := zf_ext fun a ↦ ⟨(subsetM_iff A₀ A).mp hA₀sub a, fun ha ↦ by
    by_contra hna
    obtain ⟨y, hy, _⟩ := ((funcOnM_iff A₁ e g₁).mp ((injM_iff A₁ e g₁).mp hg₁).1).2.1
      a ((hA₁ a).mpr ⟨ha, hna⟩)
    exact (emptyM_iff e).mp he y hy⟩
  exact ⟨g₀, zf_prod_uniq (hA₀eq ▸ hP₀) hP ▸ hg₀⟩

/-- Right monotonicity of `SwallowsM` along internal injections. -/
theorem zf_swallows_mono_right {A B₁ B₂ g : M} (h : SwallowsM A B₁) (hg : InjM B₁ B₂ g) :
    SwallowsM A B₂ := by
  obtain ⟨ω, hω⟩ := zf_omega_exists (M := M); obtain ⟨P, hP⟩ := zf_prod A ω
  obtain ⟨f, hf⟩ := (zf_swallows_iff_prod_omega hω hP).mp h
  obtain ⟨k, hk, _⟩ := zf_inj_comp hf hg; exact (zf_swallows_iff_prod_omega hω hP).mpr ⟨k, hk⟩

/-- Equinumerosity invariance of `SwallowsM`. -/
theorem zf_swallows_congr {A₁ A₂ B₁ B₂ : M} (hA : EquinM A₁ A₂) (hB : EquinM B₁ B₂) :
    SwallowsM A₁ B₁ ↔ SwallowsM A₂ B₂ := by
  obtain ⟨f, hf⟩ := (equinM_iff A₁ A₂).mp hA; obtain ⟨f', hf', _⟩ := zf_func_inv hf
  obtain ⟨g, hg⟩ := (equinM_iff B₁ B₂).mp hB; obtain ⟨g', hg', _⟩ := zf_func_inv hg
  exact ⟨fun h ↦ zf_swallows_mono_right (zf_swallows_mono_left h hf'.injM) hg.injM,
    fun h ↦ zf_swallows_mono_right (zf_swallows_mono_left h hf.injM) hg'.injM⟩

/-- Swallowing is closed under internal disjoint sums. -/
theorem zf_swallows_disjointSum {A₁ A₂ B z0 z1 S : M} (h₁ : SwallowsM A₁ B)
    (h₂ : SwallowsM A₂ B) (hS : DisjointSumM A₁ A₂ z0 z1 S) : SwallowsM S B := by
  obtain ⟨_, _, S₁, f₁, hS₁, hf₁⟩ := h₁; obtain ⟨_, _, S₂, f₂, hS₂, hf₂⟩ := h₂
  obtain ⟨_, _, T, hT⟩ := zf_disjointSum A₁ S₂; obtain ⟨r0, r1, SB, hSB⟩ := zf_disjointSum S B
  obtain ⟨_, hid₁⟩ := (equinM_iff A₁ A₁).mp (zf_bij_refl A₁)
  obtain ⟨_, hmap⟩ := zf_inj_disjointSum_map hid₁.injM hf₂ hT hS₁
  obtain ⟨g, hg, _⟩ := zf_inj_comp hmap hf₁
  obtain ⟨h, hh⟩ := zf_inj_comp_left (zf_disjointSum_assoc hS hSB hS₂ hT) ⟨g, hg⟩
  exact ⟨r0, r1, SB, h, hSB, hh⟩

private def isInjFormula : BF 3 := isFuncOnFormula ⊓
  bdAllMem (&0)
    (bdAllMem (&0) (bdAllMem (&1) ((hp (&2) (&3) (&5) ⊓ hp (&2) (&4) (&5)) ⟹ (&3 =' &4))))

omit hM in
private lemma realize_isInjFormula (A B f : M) :
    isInjFormula.Realize Empty.elim ![A, B, f] ↔ InjM A B f := by
  simp only [isInjFormula, BoundedFormula.realize_inf, BoundedFormula.realize_imp,
    BoundedFormula.realize_bdEqual, realize_isFuncOnFormula_iff, realize_bdAllMem, rhp,
    fin_snoc_empty, fin_snoc_cons, rbvar, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, ← relMem_iff, injM_iff, and_imp]

private def isDisjointSumFormula : BF 5 :=
  isEmptyFormula.substBound ![&2] ⊓ isSuccFormula.substBound ![&2, &3] ⊓ (∼(&2 =' &3)) ⊓
  ∀' (memFormula (&5) (&4) ⇔
    (bdExMem (&0) (kp (&2) (&6) (&5)) ⊔ bdExMem (&1) (kp (&3) (&6) (&5))))

omit hM in
private lemma realize_isDisjointSumFormula (A B z0 z1 S : M) :
    isDisjointSumFormula.Realize Empty.elim ![A, B, z0, z1, S] ↔ DisjointSumM A B z0 z1 S := by
  simp only [isDisjointSumFormula, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    BoundedFormula.realize_bdEqual, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_sup, realize_memFormula, realize_bdExMem, rsubst, comp_vecCons,
    comp_vecEmpty, rkp, realize_isEmptyFormula_iff, realize_isSuccFormula_iff, emptyM_iff,
    succM_iff, fin_snoc_empty, fin_snoc_cons, rbvar, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, ← relMem_iff, disjointSumM_iff, ne_eq, and_assoc]

private def swallowsFormula : BF 2 := ∃' ∃' ∃' ∃'
  (isDisjointSumFormula.substBound ![&0, &1, &2, &3, &4] ⊓ isInjFormula.substBound ![&4, &1, &5])

omit hM in
private lemma realize_swallowsFormula (A B : M) :
    swallowsFormula.Realize Empty.elim ![A, B] ↔ SwallowsM A B := by
  simp only [swallowsFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf, rsubst,
    comp_vecCons, comp_vecEmpty, fin_snoc_empty, fin_snoc_cons, rbvar, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, realize_isDisjointSumFormula, realize_isInjFormula,
    swallowsM_iff]

/-- Finite multiples of a swallowed set remain swallowed:
`IsFiniteOrdinalM nM → SwallowsM (nM × A) B`. -/
theorem zf_swallows_prod_fin {nM A B P : M} (hn : IsFiniteOrdinalM nM) (hP : ProdM nM A P)
    (hsw : SwallowsM A B) : SwallowsM P B := by
  let φ : BF 3 :=
    ∀' (isProdFormula.substBound ![&2, &0, &3] ⟹ swallowsFormula.substBound ![&3, &1])
  have hφ (m : M) : φ.Realize Empty.elim ![A, B, m] ↔ ∀ P : M, ProdM m A P → SwallowsM P B := by
    simp only [φ, BoundedFormula.realize_all, BoundedFormula.realize_imp, rsubst, comp_vecCons,
      comp_vecEmpty, fin_snoc_empty, fin_snoc_cons, rbvar, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, realize_isProdFormula_iff, realize_swallowsFormula]
  refine (hφ nM).mp ?_ P hP
  have hind := zf_omega_induction φ ![A, B]
    (fun e he ↦ by
      rw [fin_snoc_cons, fin_snoc_cons, fin_snoc_empty]
      exact (hφ e).mpr fun P' hP' ↦ zf_swallows_empty (zf_prod_zero_empty he hP'))
    (fun m s _ hms ih ↦ by
      rw [fin_snoc_cons, fin_snoc_cons, fin_snoc_empty] at ih ⊢
      refine (hφ s).mpr fun Ps hPs ↦ ?_
      obtain ⟨Pm, hPm⟩ := zf_prod m A; obtain ⟨_, _, S, hS⟩ := zf_disjointSum A Pm
      exact (zf_swallows_congr (zf_prod_succ_disjointSum hms hPs hPm hS) (zf_bij_refl B)).mpr
        (zf_swallows_disjointSum hsw ((hφ m).mp ih Pm hPm) hS)) nM hn
  simpa only [fin_snoc_cons, fin_snoc_empty] using hind

end SwallowsLaws

/-! ### 3. Tarski--Lindenbaum Subtraction and Pre-Swallowing Cancellation -/

section Cancellation
variable {M : Type*} [Language.setTheory.Structure M] [hM : M ⊨ zfTheory]

/-- **Tarski subtraction lemma** inside `zfTheory`: if `A ⊕ C ↪ B ⊕ C`, there exist
`A₀ ⊆ A` and `A₁ = A \ A₀` such that `SwallowsM A₀ C` and `A₁ ↪ B`. -/
theorem zf_sum_cancel_right_sub {A C z0 z1 SAC B w0 w1 SBC f : M}
    (hSAC : DisjointSumM A C z0 z1 SAC) (hSBC : DisjointSumM B C w0 w1 SBC) (hf : InjM SAC SBC f) :
    ∃ A₀ A₁ : M, SubsetM A₀ A ∧ (∀ z : M, RelMem z A₁ ↔ RelMem z A ∧ ¬ RelMem z A₀) ∧
      SwallowsM A₀ C ∧ ∃ g : M, InjM A₁ B g := by
  obtain ⟨ω, hω⟩ := zf_omega_exists (M := M)
  obtain ⟨A₀, A₁, P₀, g₀, g₁, hA₀sub, hA₁, hP₀, hg₀, hg₁⟩ :=
    zf_sum_cancel_right_prod hSAC hSBC hf hω
  exact ⟨A₀, A₁, hA₀sub, hA₁, zf_swallows_of_prod_omega hω hP₀ ⟨g₀, hg₀⟩, g₁, hg₁⟩

private lemma zf_prod_two_equin {twoM C P2C z0 z1 CC : M} (htwo : NatM 2 twoM)
    (hP2C : ProdM twoM C P2C) (hCC : DisjointSumM C C z0 z1 CC) : EquinM P2C CC := by
  obtain ⟨oneM, h1, h12⟩ := (natM_succ_iff 1 twoM).mp htwo; obtain ⟨P1C, hP1C⟩ := zf_prod oneM C
  obtain ⟨_, _, CP1C, hCP1C⟩ := zf_disjointSum C P1C
  exact zf_bij_trans (zf_prod_succ_disjointSum h12 hP2C hP1C hCP1C)
    (zf_disjointSum_congr (zf_bij_refl C) (zf_prod_one_equin h1 hP1C) hCP1C hCC)

/-- Pre-swallowing step: if `A ⊕ C ↪ B ⊕ (2 × C)`, then `A ↪ B ⊕ C`. -/
theorem zf_add_cancel_two_mul {A C z0 z1 SAC twoM P2C B w0 w1 SB2C f : M}
    (hSAC : DisjointSumM A C z0 z1 SAC) (htwo : NatM 2 twoM) (hP2C : ProdM twoM C P2C)
    (hSB2C : DisjointSumM B P2C w0 w1 SB2C) (hf : InjM SAC SB2C f) :
    ∃ u0 u1 BC g : M, DisjointSumM B C u0 u1 BC ∧ InjM A BC g := by
  obtain ⟨_, _, CC', hCC'⟩ := zf_disjointSum C C; obtain ⟨u0, u1, BC, hBC⟩ := zf_disjointSum B C
  obtain ⟨_, _, BCC, hBCC⟩ := zf_disjointSum BC C; obtain ⟨_, _, BCC', hBCC'⟩ :=
    zf_disjointSum B CC'
  obtain ⟨f', hf'⟩ := zf_inj_comp_right ⟨f, hf⟩ (zf_bij_trans
    (zf_disjointSum_congr (zf_bij_refl B) (zf_prod_two_equin htwo hP2C hCC') hSB2C hBCC')
    (zf_bij_symm (zf_disjointSum_assoc hBC hBCC hCC' hBCC')))
  obtain ⟨A₀, A₁, hA₀sub, hA₁, ⟨_, _, Ssw, fsw, hSsw, hfsw⟩, g₁, hg₁⟩ :=
    zf_sum_cancel_right_sub hSAC hBCC hf'
  obtain ⟨_, _, SA, hSA⟩ := zf_disjointSum A₁ A₀; obtain ⟨_, _, BCA₀, hBCA₀⟩ := zf_disjointSum BC A₀
  obtain ⟨_, _, CA₀, hCA₀⟩ := zf_disjointSum C A₀; obtain ⟨_, _, BCA₀', hBCA₀'⟩ :=
    zf_disjointSum B CA₀
  obtain ⟨_, _, A₀C, hA₀C⟩ := zf_disjointSum A₀ C; obtain ⟨_, _, BA₀C, hBA₀C⟩ :=
    zf_disjointSum B A₀C
  obtain ⟨_, hidA₀⟩ := (equinM_iff A₀ A₀).mp (zf_bij_refl A₀)
  obtain ⟨_, hidB⟩ := (equinM_iff B B).mp (zf_bij_refl B)
  obtain ⟨_, hstep1⟩ := zf_inj_disjointSum_map hg₁ hidA₀.injM hSA hBCA₀
  obtain ⟨fsw', hfsw'⟩ := zf_inj_comp_left
    (zf_disjointSum_congr (zf_bij_refl A₀) (zf_bij_refl C) hA₀C hSsw) ⟨fsw, hfsw⟩
  obtain ⟨_, hstep3⟩ := zf_inj_disjointSum_map hidB.injM hfsw' hBA₀C hBC
  obtain ⟨g₂, hg₂⟩ := zf_inj_comp_left (zf_disjointSum_split_subset hA₀sub hA₁ hSA) ⟨_, hstep1⟩
  obtain ⟨g₃, hg₃⟩ := zf_inj_comp_right ⟨g₂, hg₂⟩ (zf_bij_trans
    (zf_disjointSum_assoc hBC hBCA₀ hCA₀ hBCA₀')
    (zf_disjointSum_congr (zf_bij_refl B) (zf_disjointSum_comm hCA₀ hA₀C) hBCA₀' hBA₀C))
  obtain ⟨g, hg, _⟩ := zf_inj_comp hg₃ hstep3; exact ⟨u0, u1, BC, g, hBC, hg⟩

private def isSdiffFormula : BF 3 :=
  ∀' (memFormula (&3) (&2) ⇔ (memFormula (&3) (&0) ⊓ ∼(memFormula (&3) (&1))))
private def isAddMulFormula : BF 4 := ∃' ∃' ∃'
  (isProdFormula.substBound ![&1, &2, &4] ⊓ isDisjointSumFormula.substBound ![&0, &4, &5, &6, &3])
private def isDisjointSumExistsFormula : BF 3 :=
  ∃' ∃' (isDisjointSumFormula.substBound ![&0, &1, &3, &4, &2])

omit hM in
private lemma realize_fin_le_helpers (A B D m C S : M) :
    (isSdiffFormula.Realize Empty.elim ![A, B, D] ↔
      ∀ z : M, RelMem z D ↔ RelMem z A ∧ ¬ RelMem z B) ∧
    (isAddMulFormula.Realize Empty.elim ![A, m, C, S] ↔
      ∃ P z0 z1 : M, ProdM m C P ∧ DisjointSumM A P z0 z1 S) ∧
    (isDisjointSumExistsFormula.Realize Empty.elim ![A, B, S] ↔
      ∃ z0 z1 : M, DisjointSumM A B z0 z1 S) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [isSdiffFormula, BoundedFormula.realize_all, BoundedFormula.realize_iff,
      BoundedFormula.realize_inf, BoundedFormula.realize_not, realize_memFormula, fin_snoc_empty,
      fin_snoc_cons, rbvar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        ← relMem_iff]
  · simp only [isAddMulFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf, rsubst,
      comp_vecCons, comp_vecEmpty, fin_snoc_empty, fin_snoc_cons, rbvar, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, realize_isProdFormula_iff, realize_isDisjointSumFormula]
  · simp only [isDisjointSumExistsFormula, BoundedFormula.realize_ex, rsubst, comp_vecCons,
      comp_vecEmpty, fin_snoc_empty, fin_snoc_cons, rbvar, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, realize_isDisjointSumFormula]

/-- **Tarski's inequality cancellation** inside `zfTheory`: for finite ordinals `mM < nM`
(`RelMem mM nM`), if `A ⊕ (mM × C) ↪ B ⊕ (nM × C)`, then `A ↪ B ⊕ ((nM \ mM) × C)`. -/
theorem zf_add_mul_fin_le {mM nM A B C Pm Pn z0 z1 S1 w0 w1 S2 f D PD u0 u1 S3 : M}
    (hm : IsFiniteOrdinalM mM) (hn : IsFiniteOrdinalM nM) (hmn : RelMem mM nM)
    (hPm : ProdM mM C Pm) (hPn : ProdM nM C Pn) (hS1 : DisjointSumM A Pm z0 z1 S1)
    (hS2 : DisjointSumM B Pn w0 w1 S2) (hf : InjM S1 S2 f)
    (hD : ∀ z : M, RelMem z D ↔ RelMem z nM ∧ ¬ RelMem z mM)
    (hPD : ProdM D C PD) (hS3 : DisjointSumM B PD u0 u1 S3) : ∃ g : M, InjM A S3 g := by
  let φ : BF 3 := memFormula (&2) (&0) ⟹ ∀' ∀' ∀' ∀'
    ((isAddMulFormula.substBound ![&3, &2, &1, &5] ⊓ isAddMulFormula.substBound ![&4, &0, &1, &6] ⊓
      isInjFormula.ex.substBound ![&5, &6]) ⟹
     ∃' ∃' ∃' (isSdiffFormula.substBound ![&0, &2, &7] ⊓ isProdFormula.substBound ![&7, &1, &8] ⊓
       isDisjointSumExistsFormula.substBound ![&4, &8, &9] ⊓ isInjFormula.ex.substBound ![&3, &9]))
  have rsdiff (A' B' D' : M) := (realize_fin_le_helpers A' B' D' mM C S1).1
  have radd (A' m' C' S' : M) := (realize_fin_le_helpers A' B D m' C' S').2.1
  have rsum (A' B' S' : M) := (realize_fin_le_helpers A' B' D mM C S').2.2
  have hφ (m : M) : φ.Realize Empty.elim ![nM, C, m] ↔ RelMem m nM →
      ∀ A B S1 S2 : M, (∃ Pm z0 z1 : M, ProdM m C Pm ∧ DisjointSumM A Pm z0 z1 S1) →
        (∃ Pn w0 w1 : M, ProdM nM C Pn ∧ DisjointSumM B Pn w0 w1 S2) → (∃ f : M, InjM S1 S2 f) →
        ∃ D PD S3 : M, (∀ z : M, RelMem z D ↔ RelMem z nM ∧ ¬ RelMem z m) ∧
          ProdM D C PD ∧ (∃ u0 u1 : M, DisjointSumM B PD u0 u1 S3) ∧ ∃ g : M, InjM A S3 g := by
    simp only [φ, BoundedFormula.realize_imp, BoundedFormula.realize_all,
      BoundedFormula.realize_inf,
      BoundedFormula.realize_ex, realize_memFormula, rsubst, comp_vecCons, comp_vecEmpty,
      fin_snoc_empty, fin_snoc_cons, rbvar, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, radd, rsdiff, realize_isProdFormula_iff, rsum, realize_isInjFormula,
      ← relMem_iff, and_assoc, and_imp]
  have hind := zf_omega_induction φ ![nM, C]
    (fun e he ↦ by
      rw [fin_snoc_cons, fin_snoc_cons, fin_snoc_empty]
      refine (hφ e).mpr fun _ A' B' S1' S2' ⟨Pm', _, _, hPm', hS1'⟩ ⟨Pn', b0, b1, hPn', hS2'⟩
          ⟨f', hf'⟩ ↦ ?_
      have he' := (emptyM_iff e).mp he
      obtain ⟨g, hg⟩ := zf_inj_comp_left
        (zf_bij_symm (zf_disjointSum_empty_right (zf_prod_zero_empty he hPm') hS1')) ⟨f', hf'⟩
      exact ⟨nM, Pn', S2', fun z ↦ ⟨fun hz ↦ ⟨hz, he' z⟩, And.left⟩, hPn', ⟨b0, b1, hS2'⟩, g, hg⟩)
    (fun m s _ hms ih ↦ by
      rw [fin_snoc_cons, fin_snoc_cons, fin_snoc_empty] at ih ⊢
      refine (hφ s).mpr fun hsn A' B' S1' S2' ⟨Pms, _, _, hPms, hS1'⟩ ⟨Pn', b0, b1, hPn', hS2'⟩
          ⟨f', hf'⟩ ↦ ?_
      have hms' := (succM_iff m s).mp hms
      have hmn' : RelMem m nM := zf_omega_trans hn hsn ((hms' m).mpr (.inr rfl))
      obtain ⟨Pm, hPm⟩ := zf_prod m C; obtain ⟨_, _, CPm, hCPm⟩ := zf_disjointSum C Pm
      obtain ⟨_, _, AC, hAC⟩ := zf_disjointSum A' C
      obtain ⟨e0, e1, ACPm, hACPm⟩ := zf_disjointSum AC Pm
      obtain ⟨_, _, ACPm', hACPm'⟩ := zf_disjointSum A' CPm
      obtain ⟨f'', hf''⟩ := zf_inj_comp_left (zf_bij_trans
        (zf_disjointSum_assoc hAC hACPm hCPm hACPm') (zf_disjointSum_congr (zf_bij_refl A')
          (zf_bij_symm (zf_prod_succ_disjointSum hms hPms hPm hCPm)) hACPm' hS1')) ⟨f', hf'⟩
      obtain ⟨D₀, PD₀, S3₀, hD₀, hPD₀, ⟨_, _, hS3₀⟩, g₀, hg₀⟩ := (hφ m).mp ih hmn' AC B' ACPm S2'
        ⟨Pm, e0, e1, hPm, hACPm⟩ ⟨Pn', b0, b1, hPn', hS2'⟩ ⟨f'', hf''⟩
      obtain ⟨Ds, hDs⟩ := zf_sdiff nM s; obtain ⟨sings, hsings⟩ := zf_sing s
      obtain ⟨D₁, hD₁⟩ := zf_sdiff Ds sings; have hsings' := (singM_iff s sings).mp hsings
      have hDs_m : ∀ z : M, RelMem z Ds ↔ RelMem z D₀ ∧ z ≠ m := fun z ↦ by
        rw [hDs, hD₀, hms']; exact ⟨fun ⟨hzn, hzs⟩ ↦ ⟨⟨hzn, fun h ↦ hzs (.inl h)⟩,
          fun h ↦ hzs (.inr h)⟩, fun ⟨⟨hzn, hzm⟩, hne⟩ ↦ ⟨hzn, fun h ↦ h.elim hzm hne⟩⟩
      have hD₁_s : ∀ z : M, RelMem z D₁ ↔ RelMem z Ds ∧ z ≠ s := fun z ↦ by rw [hD₁, hsings']
      obtain ⟨twoM, htwo, _⟩ := zf_nat_exists (M := M) 2; obtain ⟨P2C, hP2C⟩ := zf_prod twoM C
      obtain ⟨PDs, hPDs⟩ := zf_prod Ds C; obtain ⟨PD₁, hPD₁⟩ := zf_prod D₁ C
      obtain ⟨_, _, CC, hCC⟩ := zf_disjointSum C C; obtain ⟨_, _, PDsC, hPDsC⟩ :=
        zf_disjointSum PDs C
      obtain ⟨_, _, PD₁C, hPD₁C⟩ := zf_disjointSum PD₁ C
      obtain ⟨_, _, PD₁CC, hPD₁CC⟩ := zf_disjointSum PD₁C C
      obtain ⟨_, _, PD₁2, hPD₁2⟩ := zf_disjointSum PD₁ CC
      obtain ⟨_, _, BPD₁, hBPD₁⟩ := zf_disjointSum B' PD₁
      obtain ⟨_, _, BPD₁2, hBPD₁2⟩ := zf_disjointSum BPD₁ P2C
      obtain ⟨_, _, BPD₁2', hBPD₁2'⟩ := zf_disjointSum B' PD₁2
      have hPD₀_eq : EquinM PD₀ PD₁2 := zf_bij_trans
        (zf_prod_sdiff_sing ((hD₀ m).mpr ⟨hmn', zf_mem_irrefl m⟩) hDs_m hPD₀ hPDs hPDsC)
        (zf_bij_trans (zf_disjointSum_congr (zf_prod_sdiff_sing ((hDs s).mpr ⟨hsn,
          zf_mem_irrefl s⟩) hD₁_s hPDs hPD₁ hPD₁C) (zf_bij_refl C) hPDsC hPD₁CC)
          (zf_disjointSum_assoc hPD₁C hPD₁CC hCC hPD₁2))
      obtain ⟨_, _, PD₁P2C, hPD₁P2C⟩ := zf_disjointSum PD₁ P2C
      obtain ⟨_, _, BPD₁2'', hBPD₁2''⟩ := zf_disjointSum B' PD₁P2C
      obtain ⟨g₀', hg₀'⟩ := zf_inj_comp_right ⟨g₀, hg₀⟩ (zf_bij_trans
        (zf_disjointSum_congr (zf_bij_refl B') hPD₀_eq hS3₀ hBPD₁2')
        (zf_bij_trans (zf_disjointSum_congr (zf_bij_refl B') (zf_disjointSum_congr
          (zf_bij_refl PD₁) (zf_bij_symm (zf_prod_two_equin htwo hP2C hCC)) hPD₁2 hPD₁P2C)
          hBPD₁2' hBPD₁2'') (zf_bij_symm (zf_disjointSum_assoc hBPD₁ hBPD₁2 hPD₁P2C hBPD₁2''))))
      obtain ⟨_, _, BPD₁C, g₁, hBPD₁C, hg₁⟩ := zf_add_cancel_two_mul hAC htwo hP2C hBPD₁2 hg₀'
      obtain ⟨n0, n1, S3', hS3'⟩ := zf_disjointSum B' PDs
      obtain ⟨_, _, BPD₁C', hBPD₁C'⟩ := zf_disjointSum B' PD₁C
      obtain ⟨g, hg⟩ := zf_inj_comp_right ⟨g₁, hg₁⟩ (zf_bij_trans
        (zf_disjointSum_assoc hBPD₁ hBPD₁C hPD₁C hBPD₁C')
        (zf_disjointSum_congr (zf_bij_refl B') (zf_bij_symm (zf_prod_sdiff_sing
          ((hDs s).mpr ⟨hsn, zf_mem_irrefl s⟩) hD₁_s hPDs hPD₁ hPD₁C)) hBPD₁C' hS3'))
      exact ⟨Ds, PDs, S3', hDs, hPDs, ⟨n0, n1, hS3'⟩, g, hg⟩)
  obtain ⟨D', PD', S3', hD', hPD', ⟨_, _, hS3'⟩, g, hg⟩ := (hφ mM).mp (by
    have := hind mM hm; simpa only [fin_snoc_cons, fin_snoc_empty] using this) hmn A B S1 S2
    ⟨Pm, z0, z1, hPm, hS1⟩ ⟨Pn, w0, w1, hPn, hS2⟩ ⟨f, hf⟩
  have hDEq : D' = D := zf_ext fun z ↦ (hD' z).trans (hD z).symm
  exact zf_inj_comp_right ⟨g, hg⟩ (zf_disjointSum_congr (zf_bij_refl B)
    ((zf_prod_uniq (hDEq ▸ hPD') hPD) ▸ zf_bij_refl PD') hS3' hS3)

/-- **Pre-swallowing cancellation** inside `zfTheory`: for nonzero finite ordinal `nM`,
if `A ⊕ (nM × C) ↪ B ⊕ (nM × C)`, then `A ⊕ C ↪ B ⊕ C`. -/
theorem zf_add_mul_fin_cancel_le {nM A B C Pn z0 z1 S1 w0 w1 S2 f u0 u1 SAC v0 v1 SBC : M}
    (hn : IsFiniteOrdinalM nM) (hne : ¬ EmptyM nM) (hPn : ProdM nM C Pn)
    (hS1 : DisjointSumM A Pn z0 z1 S1) (hS2 : DisjointSumM B Pn w0 w1 S2) (hf : InjM S1 S2 f)
    (hSAC : DisjointSumM A C u0 u1 SAC) (hSBC : DisjointSumM B C v0 v1 SBC) :
    ∃ g : M, InjM SAC SBC g := by
  obtain ⟨mM, hm, hms, hmn⟩ := zf_omega_pred hn hne; have hms' := (succM_iff mM nM).mp hms
  obtain ⟨Pm, hPm⟩ := zf_prod mM C; obtain ⟨_, _, CPm, hCPm⟩ := zf_disjointSum C Pm
  obtain ⟨_, _, SACPm, hSACPm⟩ := zf_disjointSum SAC Pm
  obtain ⟨_, _, SACPm', hSACPm'⟩ := zf_disjointSum A CPm
  obtain ⟨f', hf'⟩ := zf_inj_comp_left (zf_bij_trans
    (zf_disjointSum_assoc hSAC hSACPm hCPm hSACPm')
    (zf_disjointSum_congr (zf_bij_refl A)
      (zf_bij_symm (zf_prod_succ_disjointSum hms hPn hPm hCPm)) hSACPm' hS1)) ⟨f, hf⟩
  obtain ⟨D, hD⟩ := zf_sdiff nM mM; obtain ⟨PD, hPD⟩ := zf_prod D C
  obtain ⟨_, _, S3, hS3⟩ := zf_disjointSum B PD
  obtain ⟨g₀, hg₀⟩ := zf_add_mul_fin_le hm hn hmn hPm hPn hSACPm hS2 hf' hD hPD hS3
  obtain ⟨sm, hsm⟩ := zf_sing mM; have hsm' := (singM_iff mM sm).mp hsm
  have hDEq : D = sm := zf_ext fun z ↦ (hD z).trans
    ⟨fun ⟨hzn, hzm⟩ ↦ (hsm' z).mpr (((hms' z).mp hzn).resolve_left hzm),
     fun hz ↦ by rw [(hsm' z).mp hz]; exact ⟨hmn, zf_mem_irrefl mM⟩⟩
  exact zf_inj_comp_right ⟨g₀, hg₀⟩
    (zf_disjointSum_congr (zf_bij_refl B) (zf_prod_sing_equin hsm (hDEq ▸ hPD)) hS3 hSBC)

/-- **Swallowing cancellation** inside `zfTheory`: for nonzero finite ordinal `nM`,
`SwallowsM A (nM × C) → SwallowsM A C`. -/
theorem zf_swallows_of_fin_mul_right {nM A C P : M} (hn : IsFiniteOrdinalM nM)
    (hne : ¬ EmptyM nM) (hP : ProdM nM C P) (hsw : SwallowsM A P) : SwallowsM A C := by
  obtain ⟨_, _, S1, f, hS1, hf⟩ := hsw
  obtain ⟨e, he⟩ := zf_empty (M := M); obtain ⟨_, _, S2, hS2⟩ := zf_disjointSum e P
  obtain ⟨f', hf'⟩ := zf_inj_comp_right ⟨f, hf⟩ (zf_bij_symm (zf_disjointSum_empty_left he hS2))
  obtain ⟨u0, u1, SAC, hSAC⟩ := zf_disjointSum A C; obtain ⟨_, _, SeC, hSeC⟩ := zf_disjointSum e C
  obtain ⟨g, hg⟩ := zf_add_mul_fin_cancel_le hn hne hP hS1 hS2 hf' hSAC hSeC
  obtain ⟨h, hh⟩ := zf_inj_comp_right ⟨g, hg⟩ (zf_disjointSum_empty_left he hSeC)
  exact ⟨u0, u1, SAC, h, hSAC, hh⟩

end Cancellation

end Papers.arxiv_2309_11634
