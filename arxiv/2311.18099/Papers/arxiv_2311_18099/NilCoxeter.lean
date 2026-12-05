module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Hamaker, "Dual Schubert polynomials
   via a Cauchy identity", arXiv:2311.18099, https://arxiv.org/abs/2311.18099. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18099.BruhatMonk

/-!
# Reduced Words and the Fomin–Stanley NilCoxeter Expansion

This module develops reduced words `IsReducedWord`, the Fomin–Stanley NilCoxeter algebra, and
the Yang–Baxter polynomial identity expanding `schubertPoly R w` as a sum over reduced sublists of
`ncList N`, providing the algebraic core of the Billey–Jockusch–Stanley formula.

## Main declarations

* `IsReducedWord`, `finite_lists_of_bounded`, `finite_isReducedWord`,
  `mem_of_isReducedWord_of_mem_symmSubgroup`, `coxeterLength_sr_mul_sr`.
* `ncList`, `ncRel`, `ncRel_trans`, `mem_ncList_iff`, `ncList_pairwise`, `sublist_of_pairwise`.
* `schubertPoly_eq_sum_ncList_sublists`.

## Source correspondence

* `DualSchubNote.tex` (`arXiv:2311.18099`):
  * Section 2.1 (`\Red(w)`, `IsReducedWord`)
  * Section 2.2 (`\label{eq:bjs}`, NilCoxeter expansion)
-/

public section

namespace Papers.arxiv_2311_18099

open Combinatorics.DoubleSchubert

section ReducedWords

/-- A list `a` is a reduced word for `w : SymmInf` if `wordProd a = w` and
`a.length = coxeterLength w`. -/
@[expose] def IsReducedWord (w : SymmInf) (a : List ℕ) : Prop :=
  wordProd a = w ∧ a.length = coxeterLength w

/-- Definitional characterization of `IsReducedWord`. -/
lemma isReducedWord_def (w : SymmInf) (a : List ℕ) :
    IsReducedWord w a ↔ wordProd a = w ∧ a.length = coxeterLength w := Iff.rfl

@[simp] theorem isReducedWord_nil (w : SymmInf) : IsReducedWord w [] ↔ w = 1 := by
  rw [isReducedWord_def, wordProd_nil, List.length_nil]
  exact ⟨fun h ↦ h.1.symm, fun h ↦ ⟨h.symm, by simp [h]⟩⟩

@[simp] theorem isReducedWord_singleton (w : SymmInf) (i : ℕ) :
    IsReducedWord w [i] ↔ w = simpleReflection i := by
  simp only [isReducedWord_def, wordProd_singleton, List.length_singleton]
  exact ⟨fun h ↦ h.1.symm, fun h ↦ ⟨h.symm, by simp [h]⟩⟩

/-- Every letter in a reduced word of $w \in S_n$ satisfies $r + 1 < n$. -/
theorem mem_of_isReducedWord_of_mem_symmSubgroup {n : ℕ} {w : SymmInf}
    (hw : w ∈ symmSubgroup n) {a : List ℕ} (ha : IsReducedWord w a) {r : ℕ} (hr : r ∈ a) :
    r + 1 < n := by
  obtain ⟨L, hLw, _, hLbd⟩ := exists_reduced_word_of_mem_symmSubgroup hw
  exact hLbd r (mem_of_wordProd_eq_of_reduced (by rw [ha.1, ha.2]) (hLw.trans ha.1.symm) hr)

/-- Finiteness of lists of fixed length with entries bounded by `n`. -/
theorem finite_lists_of_bounded (n len : ℕ) :
    {a : List ℕ | a.length = len ∧ ∀ r ∈ a, r < n}.Finite :=
  (Set.finite_range fun f : Fin len → Fin n ↦ List.ofFn fun i ↦ (f i).1).subset fun a ⟨h, hlt⟩ ↦
    ⟨fun i ↦ ⟨a[i.1]'(h.symm ▸ i.2), hlt _ (List.getElem_mem (h.symm ▸ i.2))⟩,
      List.ext_getElem (by simp [h]) fun i hi _ ↦ by simp⟩

/-- Only finitely many lists are reduced words for a fixed $w \in S_\infty$. -/
theorem finite_isReducedWord (w : SymmInf) : {a : List ℕ | IsReducedWord w a}.Finite :=
  let ⟨n, hw⟩ := exists_mem_symmSubgroup w
  (finite_lists_of_bounded n (coxeterLength w)).subset fun _ ha ↦
    ⟨ha.2, fun _ hr ↦ Nat.lt_of_succ_lt (mem_of_isReducedWord_of_mem_symmSubgroup hw ha hr)⟩

/-- Product of two distinct simple reflections has Coxeter length `2`. -/
theorem coxeterLength_sr_mul_sr {i j : ℕ} (hne : i ≠ j) :
    coxeterLength (simpleReflection i * simpleReflection j) = 2 := by
  have hlt : ((simpleReflection i : SymmInf) : Equiv.Perm ℕ) j <
      ((simpleReflection i : SymmInf) : Equiv.Perm ℕ) (j + 1) := by
    simp only [coe_simpleReflection, Equiv.swap_apply_def]; split_ifs <;> omega
  rw [coxeterLength_mul_simpleReflection_of_lt hlt, coxeterLength_simpleReflection]

end ReducedWords

section FominStanleyNilCoxeter

private structure NC (A : Type*) [Zero A] where toFinsupp : SymmInf →₀ A

@[ext] private lemma nc_ext {A : Type*} [Zero A] {f g : NC A}
    (h : f.toFinsupp = g.toFinsupp) : f = g := by cases f; cases g; congr 1

private noncomputable def ncSingle {A : Type*} [Zero A] (w : SymmInf) (a : A) : NC A :=
  ⟨Finsupp.single w a⟩

private noncomputable def ncMul {A : Type*} [CommRing A] (f g : NC A) : NC A :=
  ⟨f.toFinsupp.sum fun u a ↦ g.toFinsupp.sum fun v b ↦
    if coxeterLength (u * v) = coxeterLength u + coxeterLength v then
      Finsupp.single (u * v) (a * b) else 0⟩

private noncomputable instance {A : Type*} [CommRing A] : Zero (NC A) := ⟨⟨0⟩⟩
private noncomputable instance {A : Type*} [CommRing A] : One (NC A) := ⟨ncSingle 1 1⟩
private noncomputable instance {A : Type*} [CommRing A] : Add (NC A) :=
  ⟨fun f g ↦ ⟨f.toFinsupp + g.toFinsupp⟩⟩
private noncomputable instance {A : Type*} [CommRing A] : Mul (NC A) := ⟨ncMul⟩
private noncomputable instance {A : Type*} [CommRing A] : Neg (NC A) := ⟨fun f ↦ ⟨-f.toFinsupp⟩⟩
private noncomputable instance {A : Type*} [CommRing A] : Sub (NC A) :=
  ⟨fun f g ↦ ⟨f.toFinsupp - g.toFinsupp⟩⟩
private noncomputable instance {A : Type*} [CommRing A] : SMul A (NC A) :=
  ⟨fun c f ↦ ⟨c • f.toFinsupp⟩⟩

private noncomputable def ncToEnd {A : Type*} [CommRing A] (f : NC A) :
    Module.End A (MvPolynomial ℕ A) := f.toFinsupp.sum fun w a ↦ a • divDiff A w

private lemma ncToEnd_zero {A : Type*} [CommRing A] : ncToEnd (0 : NC A) = 0 :=
  Finsupp.sum_zero_index
private lemma ncToEnd_single {A : Type*} [CommRing A] (w : SymmInf) (a : A) :
    ncToEnd (ncSingle w a) = a • divDiff A w := Finsupp.sum_single_index (zero_smul A _)
private lemma ncToEnd_one {A : Type*} [CommRing A] : ncToEnd (1 : NC A) = 1 :=
  (ncToEnd_single 1 (1 : A)).trans <| by rw [one_smul, divDiff_one]
private lemma ncToEnd_add {A : Type*} [CommRing A] (f g : NC A) :
    ncToEnd (f + g) = ncToEnd f + ncToEnd g :=
  Finsupp.sum_add_index' (fun _ ↦ zero_smul A _) (fun _ _ _ ↦ add_smul _ _ _)

private lemma ncToEnd_smul {A : Type*} [CommRing A] (c : A) (f : NC A) :
    ncToEnd (c • f) = c • ncToEnd f := by
  change (c • f.toFinsupp).sum (fun w a ↦ a • divDiff A w) = c • f.toFinsupp.sum _
  rw [Finsupp.sum, Finsupp.sum, Finset.sum_subset Finsupp.support_smul
    (fun w _ hw ↦ by simp [Finsupp.notMem_support_iff.mp hw]), Finset.smul_sum]
  exact Finset.sum_congr rfl fun w _ ↦ by rw [Finsupp.smul_apply, smul_eq_mul, mul_smul]

private lemma ncToEnd_mul {A : Type*} [CommRing A] (f g : NC A) :
    ncToEnd (f * g) = ncToEnd f * ncToEnd g := by
  let toAdd : (SymmInf →₀ A) →+ Module.End A (MvPolynomial ℕ A) :=
    ⟨⟨fun h ↦ ncToEnd (⟨h⟩ : NC A), ncToEnd_zero⟩, fun _ _ ↦ ncToEnd_add ⟨_⟩ ⟨_⟩⟩
  have hL : ncToEnd (f * g) = f.toFinsupp.sum fun u a ↦ g.toFinsupp.sum fun v b ↦
      if coxeterLength (u * v) = coxeterLength u + coxeterLength v then
        (a * b) • divDiff A (u * v) else 0 := by
    change toAdd (ncMul f g).toFinsupp = _; rw [ncMul, map_finsuppSum]
    refine Finsupp.sum_congr fun u _ ↦ (map_finsuppSum ..).trans <| Finsupp.sum_congr fun v _ ↦ ?_
    split_ifs <;> [exact ncToEnd_single (u * v) _; exact toAdd.map_zero]
  rw [hL, ncToEnd, ncToEnd, Finsupp.sum_mul]; refine Finsupp.sum_congr fun u _ ↦ ?_
  rw [Finsupp.mul_sum]; refine Finsupp.sum_congr fun v _ ↦ ?_; rw [smul_mul_smul_comm]
  rcases lt_or_eq_of_le (coxeterLength_mul_le u v) with hlt | heq
  · rw [ite_eq_right hlt.ne, divDiff_mul_eq_zero_of_length_lt hlt, smul_zero]
  · rw [ite_eq_left heq, divDiff_mul_of_length_add heq]

private lemma ncToEnd_injective {A : Type*} [CommRing A] :
    Function.Injective (ncToEnd : NC A → Module.End A (MvPolynomial ℕ A)) := by
  classical
  suffices h0 : ∀ h : NC A, ncToEnd h = 0 → h = 0 from fun f g hfg ↦
    nc_ext (sub_eq_zero.mp (congrArg NC.toFinsupp (h0 ⟨f.toFinsupp - g.toFinsupp⟩ (by
      have hadd := ncToEnd_add (⟨f.toFinsupp - g.toFinsupp⟩ : NC A) g
      change ncToEnd (⟨f.toFinsupp - g.toFinsupp + g.toFinsupp⟩ : NC A) = _ at hadd
      rw [sub_add_cancel, hfg] at hadd
      exact (add_right_cancel ((zero_add _).trans hadd)).symm))))
  intro h hh; obtain ⟨n, hn⟩ := exists_finset_subset_symmSubgroup h.toFinsupp.support
  have hsum : (∑ u : symmSubgroup n, Algebra.lmul A (MvPolynomial ℕ A)
      (MvPolynomial.C (h.toFinsupp u.1)) * divDiff A u.1) = 0 := by
    simp_rw [show ∀ u : symmSubgroup n, Algebra.lmul A (MvPolynomial ℕ A)
        (MvPolynomial.C (h.toFinsupp u.1)) * divDiff A u.1 = h.toFinsupp u.1 • divDiff A u.1
      from fun u ↦ by ext Q; simp [Algebra.smul_def],
      ← Finset.sum_image (f := fun w ↦ h.toFinsupp w • divDiff A w)
        fun _ _ _ _ he ↦ Subtype.ext he]
    rw [← Finsupp.sum_of_support_subset h.toFinsupp (fun w hw ↦ Finset.mem_image.mpr
      ⟨⟨w, hn w hw⟩, Finset.mem_univ _, rfl⟩) (fun w a ↦ a • divDiff A w)
      fun _ _ ↦ zero_smul A _]; exact hh
  have hP0 := eq_zero_of_sum_lmul_divDiff_eq_zero hsum
  apply nc_ext; ext w; change h.toFinsupp w = 0
  by_cases hw : w ∈ h.toFinsupp.support
  · exact MvPolynomial.C_injective ℕ A (by simpa using hP0 ⟨w, hn w hw⟩)
  · exact Finsupp.notMem_support_iff.mp hw

private noncomputable instance instRingNC {A : Type*} [CommRing A] : Ring (NC A) where
  add_assoc _ _ _ := nc_ext (add_assoc _ _ _); zero_add _ := nc_ext (zero_add _)
  add_zero _ := nc_ext (add_zero _); nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := nc_ext (neg_add_cancel _); sub_eq_add_neg _ _ := nc_ext (sub_eq_add_neg _ _)
  add_comm _ _ := nc_ext (add_comm _ _)
  mul_assoc _ _ _ := ncToEnd_injective (by simp [ncToEnd_mul, mul_assoc])
  one_mul _ := ncToEnd_injective (by simp [ncToEnd_mul, ncToEnd_one])
  mul_one _ := ncToEnd_injective (by simp [ncToEnd_mul, ncToEnd_one])
  left_distrib _ _ _ := ncToEnd_injective (by simp [ncToEnd_mul, ncToEnd_add, mul_add])
  right_distrib _ _ _ := ncToEnd_injective (by simp [ncToEnd_mul, ncToEnd_add, add_mul])
  zero_mul _ := ncToEnd_injective (by simp [ncToEnd_mul, ncToEnd_zero])
  mul_zero _ := ncToEnd_injective (by simp [ncToEnd_mul, ncToEnd_zero])

private noncomputable instance instAlgebraNC {A : Type*} [CommRing A] : Algebra A (NC A) where
  algebraMap :=
    { toFun := fun c ↦ ncSingle 1 c, map_one' := rfl
      map_mul' := fun _ _ ↦ ncToEnd_injective (by
        rw [ncToEnd_mul, ncToEnd_single, ncToEnd_single, ncToEnd_single, divDiff_one,
          smul_mul_smul_comm, mul_one])
      map_zero' := nc_ext (Finsupp.single_zero _)
      map_add' := fun _ _ ↦ nc_ext (Finsupp.single_add _ _ _) }
  commutes' _ _ := ncToEnd_injective (by
    dsimp; rw [ncToEnd_mul, ncToEnd_mul, ncToEnd_single, divDiff_one, smul_mul_assoc, one_mul,
      mul_smul_comm, mul_one])
  smul_def' _ _ := ncToEnd_injective (by
    dsimp; rw [ncToEnd_smul, ncToEnd_mul, ncToEnd_single, divDiff_one, smul_mul_assoc, one_mul])

private noncomputable def ncMap {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) :
    NC A →+* NC B where
  toFun f := ⟨f.toFinsupp.mapRange φ φ.map_zero⟩
  map_one' := nc_ext (by
    change (ncSingle (1 : SymmInf) (1 : A)).toFinsupp.mapRange φ φ.map_zero =
      (ncSingle (1 : SymmInf) (1 : B)).toFinsupp; simp [ncSingle, Finsupp.mapRange_single])
  map_mul' f g := nc_ext <| by
    change (ncMul f g).toFinsupp.mapRange φ φ.map_zero =
      (ncMul ⟨f.toFinsupp.mapRange φ φ.map_zero⟩ ⟨g.toFinsupp.mapRange φ φ.map_zero⟩).toFinsupp
    rw [ncMul, ncMul]; dsimp only
    let ψ : (SymmInf →₀ A) →+ (SymmInf →₀ B) := Finsupp.mapRange.addMonoidHom φ.toAddMonoidHom
    change ψ _ = _; symm
    rw [map_finsuppSum, Finsupp.sum_mapRange_index (fun _ ↦ by
      rw [Finsupp.sum]; exact Finset.sum_eq_zero fun _ _ ↦ by simp)]
    refine Finsupp.sum_congr fun u _ ↦ ?_
    rw [map_finsuppSum, Finsupp.sum_mapRange_index (fun _ ↦ by simp)]
    exact Finsupp.sum_congr fun v _ ↦ by split_ifs <;> simp [ψ, Finsupp.mapRange_single]
  map_zero' := nc_ext (Finsupp.mapRange_zero (hf := φ.map_zero))
  map_add' _ _ := nc_ext (Finsupp.mapRange_add (hf := φ.map_zero) φ.map_add _ _)

private noncomputable def ncGen {A : Type*} [CommRing A] (i : ℕ) : NC A :=
  ncSingle (simpleReflection i) 1

private lemma ncMap_smul {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (c : A)
    (f : NC A) : ncMap φ (c • f) = φ c • ncMap φ f :=
  nc_ext <| by ext w; exact φ.map_mul c (f.toFinsupp w)

private lemma ncGen_mul_self {A : Type*} [CommRing A] (i : ℕ) :
    (ncGen i : NC A) * ncGen i = 0 := ncToEnd_injective <| by
  rw [ncToEnd_mul, ncGen, ncToEnd_single, one_smul, ncToEnd_zero]
  exact divDiff_mul_eq_zero_of_length_lt (by simp [coxeterLength_simpleReflection])

private lemma ncGen_comm {A : Type*} [CommRing A] {i j : ℕ} (h : i + 2 ≤ j ∨ j + 2 ≤ i) :
    (ncGen i : NC A) * ncGen j = ncGen j * ncGen i := ncToEnd_injective <| by
  rw [ncToEnd_mul, ncToEnd_mul, ncGen, ncGen, ncToEnd_single, ncToEnd_single, one_smul, one_smul,
    divDiff_mul_of_length_add, divDiff_mul_of_length_add, simpleReflection_comm h] <;>
    rw [coxeterLength_simpleReflection, coxeterLength_simpleReflection,
      coxeterLength_sr_mul_sr (by omega)]

private lemma ncGen_braid {A : Type*} [CommRing A] (i : ℕ) :
    (ncGen i : NC A) * ncGen (i + 1) * ncGen i = ncGen (i + 1) * ncGen i * ncGen (i + 1) := by
  have h12 := coxeterLength_sr_mul_sr (by omega : i ≠ i + 1)
  have h21 := coxeterLength_sr_mul_sr (by omega : i + 1 ≠ i)
  have h121 : coxeterLength (simpleReflection i * simpleReflection (i + 1) * simpleReflection i) =
      3 := by
    rw [coxeterLength_mul_simpleReflection_of_lt (by
      simp only [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, coe_simpleReflection,
        Equiv.swap_apply_def]; split_ifs <;> omega), h12]
  apply ncToEnd_injective; simp only [ncToEnd_mul, ncGen, ncToEnd_single, one_smul]
  rw [divDiff_mul_of_length_add (by simp [h12]), divDiff_mul_of_length_add (by simp [h12, h121]),
    divDiff_mul_of_length_add (by simp [h21]),
    divDiff_mul_of_length_add (by rw [← simpleReflection_braid i, h121, h21,
      coxeterLength_simpleReflection]), simpleReflection_braid i]

private noncomputable def ncFactor {A : Type*} [CommRing A] (i : ℕ) (x : A) : NC A :=
  1 + x • ncGen i

private lemma ncMap_ncFactor {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (i : ℕ)
    (x : A) : ncMap φ (ncFactor i x) = ncFactor i (φ x) := by
  have hg : ncMap φ (ncGen i) = ncGen i := nc_ext <| by
    dsimp [ncMap, ncGen, ncSingle]; rw [Finsupp.mapRange_single, φ.map_one]
  rw [ncFactor, map_add, map_one, ncMap_smul, hg, ncFactor]

private lemma ncFactor_mul {A : Type*} [CommRing A] (i : ℕ) (x y : A) :
    ncFactor i x * ncFactor i y = ncFactor i (x + y) := by
  simp only [ncFactor, mul_add, add_mul, one_mul, mul_one, smul_mul_smul_comm, ncGen_mul_self,
    smul_zero, add_zero, add_smul, add_assoc]

private lemma ncFactor_comm {A : Type*} [CommRing A] {i j : ℕ} (h : i + 2 ≤ j ∨ j + 2 ≤ i)
    (x y : A) : ncFactor i x * ncFactor j y = ncFactor j y * ncFactor i x := by
  simp only [ncFactor, mul_add, add_mul, one_mul, mul_one, smul_mul_smul_comm, ncGen_comm h,
    mul_comm x y]; abel

private lemma ncFactor_yangBaxter {A : Type*} [CommRing A] (i : ℕ) (x y : A) :
    ncFactor i x * ncFactor (i + 1) (x + y) * ncFactor i y =
      ncFactor (i + 1) y * ncFactor i (x + y) * ncFactor (i + 1) x := by
  simp only [ncFactor, mul_add, add_mul, one_mul, mul_one, smul_mul_smul_comm, ncGen_mul_self,
    smul_zero, add_zero, ncGen_braid i]
  rw [show (x * x * y + x * y * y) • ((ncGen (i + 1) : NC A) * ncGen i * ncGen (i + 1)) =
      (y * x * x + y * y * x) • (ncGen (i + 1) * ncGen i * ncGen (i + 1)) from by congr 1; ring,
    show (x * x + x * y) • ((ncGen i : NC A) * ncGen (i + 1)) =
      (x * x + y * x) • (ncGen i * ncGen (i + 1)) from by congr 1; ring,
    show (x * y + y * y) • ((ncGen (i + 1) : NC A) * ncGen i) =
      (y * x + y * y) • (ncGen (i + 1) * ncGen i) from by congr 1; ring]
  simp only [add_smul]; abel

private noncomputable def ncBlock {A : Type*} [CommRing A] (a b : ℕ) (t : A) : NC A :=
  ((List.Ico a (b + 1)).reverse.map fun j ↦ ncFactor j t).prod

private lemma ncMap_ncBlock {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (a b : ℕ) (t : A) : ncMap φ (ncBlock a b t) = ncBlock a b (φ t) := by
  simp only [ncBlock, map_list_prod, List.map_map, Function.comp_def, ncMap_ncFactor]

private lemma ncBlock_of_gt {A : Type*} [CommRing A] {a b : ℕ} (h : b < a) (t : A) :
    (ncBlock a b t : NC A) = 1 := by
  rw [ncBlock, List.Ico.eq_empty_iff.mpr (by omega : b + 1 ≤ a)]; simp

private lemma ncBlock_eq_mul_ncFactor {A : Type*} [CommRing A] {a b : ℕ} (h : a ≤ b) (t : A) :
    (ncBlock a b t : NC A) = ncBlock (a + 1) b t * ncFactor a t := by
  rw [ncBlock, List.Ico.eq_cons (by omega : a < b + 1), List.reverse_cons, List.map_append,
    List.prod_append, List.map_singleton, List.prod_singleton]; rfl

private lemma ncFactor_comm_ncBlock {A : Type*} [CommRing A] {a c b : ℕ} (hac : a + 2 ≤ c)
    (t s : A) : (ncFactor a t : NC A) * ncBlock c b s = ncBlock c b s * ncFactor a t := by
  rw [ncBlock]; refine Commute.list_prod_right _ _ fun x hx ↦ ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
  rw [List.mem_reverse, List.Ico.mem] at hj; exact ncFactor_comm (Or.inl (by omega)) t s

private lemma ncBlock_comm_aux {A : Type*} [CommRing A] (x y : A) :
    ∀ (d a : ℕ), ncBlock a (a + d) x * ncBlock (a + 1) (a + d) y * ncFactor a (y - x) =
      ncBlock a (a + d) y * ncBlock (a + 1) (a + d) x
  | 0, a => by
    simp only [Nat.add_zero, ncBlock_of_gt (Nat.lt_succ_self a), mul_one,
      ncBlock_eq_mul_ncFactor le_rfl, one_mul, ncFactor_mul, add_sub_cancel]
  | d + 1, a => by
    have h1 : a ≤ a + (d + 1) := by omega
    have h2 : a + 1 ≤ a + (d + 1) := by omega
    have ih := ncBlock_comm_aux x y d (a + 1)
    rw [show a + 1 + d = a + (d + 1) by omega, show a + 1 + 1 = a + 2 by omega] at ih
    rw [ncBlock_eq_mul_ncFactor h1 x, ncBlock_eq_mul_ncFactor h2 y,
      show a + 1 + 1 = a + 2 by omega,
      show (ncFactor (a + 1) y : NC A) = ncFactor (a + 1) (x + (y - x)) by rw [add_sub_cancel],
      mul_assoc (ncBlock (a + 1) _ x), ← mul_assoc (ncFactor a x) (ncBlock (a + 2) _ y),
      ncFactor_comm_ncBlock (by omega : a + 2 ≤ a + 2)]
    simp only [mul_assoc]
    rw [← mul_assoc (ncFactor a x), ncFactor_yangBaxter a x (y - x), add_sub_cancel]
    simp only [mul_assoc]
    rw [← mul_assoc (ncBlock (a + 2) _ y), ← mul_assoc (ncBlock (a + 1) _ x),
      ← mul_assoc (ncBlock (a + 1) _ x), ih]
    simp only [mul_assoc]
    rw [← mul_assoc (ncBlock (a + 2) _ x), ← ncFactor_comm_ncBlock (by omega : a + 2 ≤ a + 2),
      ncBlock_eq_mul_ncFactor h1 y, ncBlock_eq_mul_ncFactor h2 x, show a + 1 + 1 = a + 2 by omega]
    simp only [mul_assoc]

private noncomputable def ncPoly (R : Type*) [CommRing R] (N : ℕ) : NC (MvPolynomial ℕ R) :=
  ((List.range N).map fun i ↦ ncBlock i (N - 1) (MvPolynomial.X i)).prod

private lemma ncMap_rename_ncBlock_prod {R : Type*} [CommRing R] (N r : ℕ) (L : List ℕ)
    (hL : ∀ i ∈ L, i ≠ r ∧ i ≠ r + 1) :
    ((L.map (ncMap (MvPolynomial.rename (Equiv.swap r (r + 1))).toRingHom ∘
      fun i ↦ ncBlock i (N - 1) (MvPolynomial.X i : MvPolynomial ℕ R))).prod) =
      ((L.map fun i ↦ ncBlock i (N - 1) (MvPolynomial.X i)).prod) :=
  congrArg List.prod (List.map_congr_left fun i hi ↦ by
    rw [Function.comp_apply, ncMap_ncBlock, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      MvPolynomial.rename_X, Equiv.swap_apply_of_ne_of_ne (hL i hi).1 (hL i hi).2])

private lemma ncMap_rename_ncPoly_of_lt {R : Type*} [CommRing R] {N r : ℕ} (hr : r < N) :
    ncMap (MvPolynomial.rename (Equiv.swap r (r + 1))).toRingHom (ncPoly R N) =
      ncPoly R N * ncFactor r (MvPolynomial.X (r + 1) - MvPolynomial.X r) := by
  have hpre := ncMap_rename_ncBlock_prod (R := R) N r (List.range r) fun i hi ↦
    have := List.mem_range.mp hi; ⟨by omega, by omega⟩
  by_cases hr1 : r + 1 = N
  · subst hr1
    rw [ncPoly, List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, map_mul, map_list_prod, List.map_map, hpre, ncMap_ncBlock,
      Nat.add_sub_cancel, ncBlock_eq_mul_ncFactor le_rfl]
    conv_rhs => rw [ncBlock_eq_mul_ncFactor le_rfl]
    simp only [ncBlock_of_gt (Nat.lt_succ_self r), one_mul]
    rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.rename_X,
      Equiv.swap_apply_left, mul_assoc, ncFactor_mul, add_sub_cancel]
  · have hrN : r + 1 < N := by omega
    have hsplit : List.range N = List.range r ++ [r, r + 1] ++ List.Ico (r + 2) N := by
      rw [← List.Ico.zero_bot, ← List.Ico.append_consecutive (by omega : 0 ≤ r) hr.le,
        List.Ico.zero_bot, List.Ico.eq_cons hr, List.Ico.eq_cons hrN]; simp
    have hsuf := ncMap_rename_ncBlock_prod (R := R) N r (List.Ico (r + 2) N) fun j hj ↦
      have := (List.Ico.mem.mp hj).1; ⟨by omega, by omega⟩
    have hcomm_suf :
        Commute (ncFactor r (MvPolynomial.X (r + 1) - MvPolynomial.X r : MvPolynomial ℕ R))
          ((List.Ico (r + 2) N).map fun j ↦ ncBlock j (N - 1) (MvPolynomial.X j)).prod :=
      Commute.list_prod_right _ _ fun x hx ↦ by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
        exact ncFactor_comm_ncBlock (List.Ico.mem.mp hj).1 _ _
    rw [ncPoly, hsplit]
    simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, map_mul, map_list_prod, List.map_map]
    rw [hpre, hsuf, ncMap_ncBlock, ncMap_ncBlock, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      MvPolynomial.rename_X, MvPolynomial.rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (by omega : r ≤ N - 1)
    have hcomm_b := ncBlock_comm_aux (MvPolynomial.X r : MvPolynomial ℕ R)
      (MvPolynomial.X (r + 1)) d r
    rw [← hd] at hcomm_b; rw [← hcomm_b]; simp only [mul_assoc, hcomm_suf.eq]

private lemma toFinsupp_mul_ncGen {A : Type*} [CommRing A] (f : NC A) (r : ℕ) (w : SymmInf) :
    (f * ncGen r).toFinsupp w =
      if coxeterLength (w * simpleReflection r) < coxeterLength w then
        f.toFinsupp (w * simpleReflection r) else 0 := by
  change (ncMul f (ncSingle (simpleReflection r) 1)).toFinsupp w = _
  have hsum : (ncMul f (ncSingle (simpleReflection r) 1)).toFinsupp =
      f.toFinsupp.sum fun u a ↦ if coxeterLength (u * simpleReflection r) =
        coxeterLength u + 1 then Finsupp.single (u * simpleReflection r) a else 0 := by
    rw [ncMul, ncSingle]; dsimp only
    exact Finsupp.sum_congr fun u _ ↦ by
      rw [Finsupp.sum_single_index (by simp), mul_one, coxeterLength_simpleReflection]
  rw [hsum, Finsupp.sum_apply, Finsupp.sum]
  have hle := coxeterLength_mul_le (w * simpleReflection r) (simpleReflection r)
  rw [mul_assoc, simpleReflection_mul_self, mul_one, coxeterLength_simpleReflection] at hle
  rw [Finset.sum_eq_single (w * simpleReflection r)]
  · rw [mul_assoc, simpleReflection_mul_self, mul_one]
    split_ifs <;> first | exact Finsupp.single_eq_same | omega | rfl
  · intro u _ hne
    have hne' : u * simpleReflection r ≠ w := fun he ↦ hne <| by
      simpa [mul_assoc] using congrArg (· * simpleReflection r) he
    split_ifs <;> simp [hne']
  · intro hnot; split_ifs <;> simp [Finsupp.notMem_support_iff.mp hnot]

private lemma coxeterLength_lt_of_mem_symmSubgroup_of_le {N r : ℕ} {w : SymmInf}
    (hw : w ∈ symmSubgroup (N + 1)) (hr : N ≤ r) :
    coxeterLength w < coxeterLength (w * simpleReflection r) := by
  rw [coxeterLength_lt_mul_simpleReflection_iff, (mem_symmSubgroup_iff.mp hw) (r + 1) (by omega)]
  rcases eq_or_lt_of_le hr with rfl | hlt
  · exact apply_lt_of_mem_symmSubgroup hw (Nat.lt_succ_self _)
  · rw [(mem_symmSubgroup_iff.mp hw) r (by omega)]; omega

private lemma adjNatDivDiff_ncPoly {R : Type*} [CommRing R] {N : ℕ} {w : SymmInf}
    (hw : w ∈ symmSubgroup (N + 1)) (r : ℕ) :
    adjNatDivDiff R r ((ncPoly R N).toFinsupp w) =
      if coxeterLength (w * simpleReflection r) < coxeterLength w then
        (ncPoly R N).toFinsupp (w * simpleReflection r) else 0 := by
  by_cases hr : r < N
  · rw [adjNatDivDiff_eq_iff]
    let Δ : MvPolynomial ℕ R := MvPolynomial.X (r + 1) - MvPolynomial.X r
    have hmap := congrArg (fun f : NC (MvPolynomial ℕ R) ↦ f.toFinsupp w)
      (ncMap_rename_ncPoly_of_lt (R := R) hr)
    have hR : (ncPoly R N * ncFactor r Δ).toFinsupp w = (ncPoly R N).toFinsupp w + Δ *
        if coxeterLength (w * simpleReflection r) < coxeterLength w then
          (ncPoly R N).toFinsupp (w * simpleReflection r) else 0 := by
      rw [ncFactor, mul_add, mul_one, mul_smul_comm]
      change (ncPoly R N).toFinsupp w + Δ * (ncPoly R N * ncGen r).toFinsupp w = _
      rw [toFinsupp_mul_ncGen]
    change (MvPolynomial.rename (Equiv.swap r (r + 1))) ((ncPoly R N).toFinsupp w) = _ at hmap
    rw [hR] at hmap; rw [hmap]; ring
  · have hlt_mul := coxeterLength_lt_of_mem_symmSubgroup_of_le hw (Nat.le_of_not_lt hr)
    rw [ite_eq_right (not_lt.mpr hlt_mul.le), adjNatDivDiff_eq_zero_iff]
    have hmap : ncMap (MvPolynomial.rename (Equiv.swap r (r + 1))).toRingHom (ncPoly R N) =
        ncPoly R N := by
      rw [ncPoly, map_list_prod, List.map_map]
      exact ncMap_rename_ncBlock_prod N r (List.range N) fun i hi ↦
        have := List.mem_range.mp hi; ⟨by omega, by omega⟩
    exact congrArg (fun f : NC (MvPolynomial ℕ R) ↦ f.toFinsupp w) hmap

private lemma ncPoly_toFinsupp_eq_schubertPoly_aux (R : Type*) [CommRing R] (N : ℕ) :
    ∀ (k : ℕ) (w : SymmInf), w ∈ symmSubgroup (N + 1) → coxeterLength w = k →
      (ncPoly R N).toFinsupp w = schubertPoly R w := fun k ↦ by
  refine Nat.strong_induction_on k fun k ih w hw hk ↦ sub_eq_zero.mp ?_
  refine eq_zero_of_constantCoeff_eq_zero_of_forall_adjNatDivDiff_eq_zero ?_ fun r ↦ ?_
  · classical
    rw [map_sub, constantCoeff_schubertPoly]
    have hc0 : ncMap (MvPolynomial.constantCoeff : MvPolynomial ℕ R →+* R) (ncPoly R N) = 1 := by
      rw [ncPoly, map_list_prod, List.map_map]; refine List.prod_eq_one fun x hx ↦ ?_
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      rw [Function.comp_apply, ncMap_ncBlock, MvPolynomial.constantCoeff_X, ncBlock]
      exact List.prod_eq_one fun y hy ↦ by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy; simp [ncFactor]
    have hc := congrArg (fun f : NC R ↦ f.toFinsupp w) hc0
    have hcR : (1 : NC R).toFinsupp w = if w = 1 then (1 : R) else 0 := by
      change (Finsupp.single (1 : SymmInf) (1 : R)) w = _; by_cases hw1 : w = 1 <;> simp [hw1]
    change MvPolynomial.constantCoeff ((ncPoly R N).toFinsupp w) = (1 : NC R).toFinsupp w at hc
    rw [hc, hcR, sub_self]
  · rw [map_sub, adjNatDivDiff_ncPoly hw r, adjNatDivDiff_schubertPoly]
    split_ifs with hlt
    · have hrN : r < N := by
        by_contra hnot
        have := coxeterLength_lt_of_mem_symmSubgroup_of_le hw (Nat.le_of_not_lt hnot); omega
      have hw' := mul_mem hw ((simpleReflection_mem_symmSubgroup_iff r (N + 1)).mpr (by omega))
      have hlen' := coxeterLength_mul_simpleReflection_add_one_of_gt
        (coxeterLength_mul_simpleReflection_lt_iff.mp hlt)
      rw [ih (coxeterLength (w * simpleReflection r)) (by omega) _ hw' rfl, sub_self]
    · exact sub_self 0

/-- Canonical ordered list of pairs `(i, j)` with `i ≤ j < N`, ordered lexicographically in `i`
and descending in `j`. -/
def ncList (N : ℕ) : List (ℕ × ℕ) :=
  (List.range N).flatMap fun i ↦ (List.Ico i N).reverse.map (i, ·)

/-- Definitional unfolding of `ncList`. -/
lemma ncList_def (N : ℕ) :
    ncList N = (List.range N).flatMap fun i ↦ (List.Ico i N).reverse.map (i, ·) := (rfl)

/-- Strict order on `ℕ × ℕ` matching `ncList N` (increasing first entry, decreasing second entry).
-/
@[expose] def ncRel (p q : ℕ × ℕ) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ q.2 < p.2)

/-- Definitional unfolding of `ncRel`. -/
lemma ncRel_def (p q : ℕ × ℕ) : ncRel p q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ q.2 < p.2) := Iff.rfl

/-- Transitivity of `ncRel`. -/
theorem ncRel_trans {x y z : ℕ × ℕ} (hxy : ncRel x y) (hyz : ncRel y z) : ncRel x z := by
  rcases hxy with h1 | ⟨h1, h2⟩ <;> rcases hyz with h3 | ⟨h3, h4⟩ <;> simp [ncRel] <;> omega

/-- Membership characterization for `ncList N`. -/
theorem mem_ncList_iff {N : ℕ} {p : ℕ × ℕ} : p ∈ ncList N ↔ p.1 ≤ p.2 ∧ p.2 < N := by
  simp only [ncList, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_reverse,
    List.Ico.mem]
  exact ⟨fun ⟨_, _, _, ⟨hij, hjN⟩, rfl⟩ ↦ ⟨hij, hjN⟩,
    fun ⟨hp1, hp2⟩ ↦ ⟨p.1, by omega, p.2, ⟨hp1, hp2⟩, rfl⟩⟩

/-- Pairwise strict ordering of `ncList N` under `ncRel`. -/
theorem ncList_pairwise (N : ℕ) : (ncList N).Pairwise ncRel := by
  rw [ncList, List.pairwise_flatMap]; refine ⟨fun i _ ↦ ?_, ?_⟩
  · rw [List.pairwise_map]
    exact (List.pairwise_reverse.mpr (List.Ico.pairwise_lt i N)).imp fun h ↦ Or.inr ⟨rfl, h⟩
  · refine (List.Ico.zero_bot N ▸ List.Ico.pairwise_lt 0 N).imp fun hi x hx y hy ↦ ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    exact Or.inl hi

/-- A `Pairwise R` list contained in another `Pairwise R` list (for strict partial order `R`) is
a sublist. -/
theorem sublist_of_pairwise {α : Type*} {R : α → α → Prop}
    (h_irrefl : ∀ x, ¬ R x x) (h_trans : ∀ {x y z}, R x y → R y z → R x z) :
    ∀ {s L : List α}, s.Pairwise R → L.Pairwise R → (∀ x ∈ s, x ∈ L) → s.Sublist L
  | [], _, _, _, _ => List.nil_sublist _
  | _ :: _, [], _, _, hsub => False.elim (List.not_mem_nil (hsub _ (List.mem_cons_self ..)))
  | b :: s', a :: L', hs, hL, hsub => by
    rcases List.mem_cons.mp (hsub b (List.mem_cons_self ..)) with rfl | hbL
    · refine List.Sublist.cons_cons b (sublist_of_pairwise h_irrefl h_trans
        (List.pairwise_cons.mp hs).2 (List.pairwise_cons.mp hL).2 fun x hx ↦ ?_)
      rcases List.mem_cons.mp (hsub x (List.mem_cons_of_mem b hx)) with rfl | hxL
      · exact False.elim (h_irrefl x ((List.pairwise_cons.mp hs).1 x hx))
      · exact hxL
    · refine List.Sublist.cons a (sublist_of_pairwise h_irrefl h_trans hs
        (List.pairwise_cons.mp hL).2 fun x hx ↦ ?_)
      rcases List.mem_cons.mp (hsub x hx) with rfl | hxL
      · rcases List.mem_cons.mp hx with rfl | hxs'
        · exact hbL
        · exact False.elim (h_irrefl x (h_trans ((List.pairwise_cons.mp hL).1 b hbL)
            ((List.pairwise_cons.mp hs).1 x hxs')))
      · exact hxL

private lemma list_flatMap_pair_sum {α B : Type*} [AddCommMonoid B] (M : List α) (f g : α → B) :
    (M.flatMap fun s ↦ [f s, g s]).sum = (M.map f).sum + (M.map g).sum := by
  induction M with | nil => simp | cons _ _ ih => simp [List.flatMap_cons, ih]; abel

private lemma prod_ncFactor_eq_sum_sublists {A : Type*} [CommRing A] :
    ∀ (L : List (ℕ × ℕ)) (x : (ℕ × ℕ) → A),
      (L.map fun p ↦ ncFactor p.2 (x p)).prod =
        (L.sublists.map fun s ↦ (s.map x).prod • (s.map fun p ↦ (ncGen p.2 : NC A)).prod).sum
  | [], x => by simp [one_smul]
  | p :: L, x => by
    let f (s : List (ℕ × ℕ)) : NC A := (s.map x).prod • (s.map fun q ↦ (ncGen q.2 : NC A)).prod
    rw [List.map_cons, List.prod_cons, prod_ncFactor_eq_sum_sublists L x, List.sublists_cons]
    change _ = ((L.sublists.flatMap fun s ↦ [s, p :: s]).map f).sum; rw [List.map_flatMap]
    have hf : L.sublists.flatMap (fun s ↦ ([s, p :: s] : List (List (ℕ × ℕ))).map f) =
        L.sublists.flatMap fun s ↦ [f s, (x p • (ncGen p.2 : NC A)) * f s] :=
      congrArg List.flatten <| List.map_congr_left fun s _ ↦ by
        dsimp [f]; simp only [List.map_cons, List.prod_cons, smul_mul_smul_comm, List.map_nil]
    rw [hf, list_flatMap_pair_sum, List.sum_map_mul_left, ncFactor, add_mul, one_mul]

private lemma prod_ncGen_eq_ite {A : Type*} [CommRing A] :
    ∀ (a : List ℕ), (a.map (ncGen : ℕ → NC A)).prod =
      if a.length = coxeterLength (wordProd a) then ncSingle (wordProd a) 1 else 0
  | [] => by simp; rfl
  | j :: a => by
    rw [List.map_cons, List.prod_cons, prod_ncGen_eq_ite a, List.length_cons, wordProd_cons]
    have hle1 := coxeterLength_mul_le (simpleReflection j) (wordProd a)
    have hle2 := coxeterLength_wordProd_le a; rw [coxeterLength_simpleReflection] at hle1
    split_ifs with ha hja
    · exact ncToEnd_injective (by
        rw [ncToEnd_mul, ncGen, ncToEnd_single, ncToEnd_single, ncToEnd_single, one_smul,
          one_smul, one_smul, divDiff_mul_of_length_add (by rw [coxeterLength_simpleReflection,
            ← ha, add_comm, hja])])
    · exact ncToEnd_injective (by
        rw [ncToEnd_mul, ncGen, ncToEnd_single, ncToEnd_single, one_smul, one_smul, ncToEnd_zero]
        exact divDiff_mul_eq_zero_of_length_lt (by rw [coxeterLength_simpleReflection]; omega))
    · rw [mul_zero]; omega
    · rw [mul_zero]

private lemma list_flatMap_eq {α β : Type*} (f : α → List β) (l : List α) :
    l.flatMap f = (l.map f).flatten := by induction l <;> simp [*]

/-- Fomin–Stanley Yang–Baxter sublist expansion of `schubertPoly R w` for
$w \in S_{N+1}$. -/
theorem schubertPoly_eq_sum_ncList_sublists (R : Type*) [CommRing R] {N : ℕ} {w : SymmInf}
    [DecidablePred (IsReducedWord w)] (hw : w ∈ symmSubgroup (N + 1)) :
    schubertPoly R w =
      ∑ s ∈ (ncList N).sublists.toFinset with IsReducedWord w (s.map Prod.snd),
        ((s.map Prod.fst).map MvPolynomial.X).prod := by
  classical
  rw [← ncPoly_toFinsupp_eq_schubertPoly_aux R N (coxeterLength w) w hw rfl]
  have hprod_eq : ncPoly R N = ((ncList N).map fun p ↦
      ncFactor p.2 (MvPolynomial.X p.1 : MvPolynomial ℕ R)).prod := by
    rw [ncPoly, ncList, list_flatMap_eq]
    simp only [List.map_flatten, List.prod_flatten, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun i hi ↦ by
      have := List.mem_range.mp hi; simp [Function.comp_def, ncBlock, show N - 1 + 1 = N by omega])
  have hnodup : (ncList N).sublists.Nodup := List.Nodup.sublists <| by
    rw [List.Nodup]; exact (ncList_pairwise N).imp fun h heq ↦ by subst heq; simp [ncRel] at h
  rw [hprod_eq, prod_ncFactor_eq_sum_sublists]
  let ev : NC (MvPolynomial ℕ R) →+ MvPolynomial ℕ R :=
    { toFun := fun f ↦ f.toFinsupp w, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  change ev _ = _; rw [AddMonoidHom.map_list_sum, List.map_map]
  have hterm : ((ncList N).sublists.map (ev ∘ fun s ↦
      ((s.map (fun p : ℕ × ℕ ↦ (MvPolynomial.X p.1 : MvPolynomial ℕ R))).prod) •
        ((s.map fun p : ℕ × ℕ ↦ (ncGen p.2 : NC (MvPolynomial ℕ R))).prod))).sum =
      ((ncList N).sublists.map fun s ↦ if IsReducedWord w (s.map Prod.snd) then
        ((s.map Prod.fst).map MvPolynomial.X).prod else 0).sum := by
    refine congrArg List.sum (List.map_congr_left fun s _ ↦ ?_)
    change _ * ((s.map fun p : ℕ × ℕ ↦ (ncGen p.2 : NC (MvPolynomial ℕ R))).prod).toFinsupp w = _
    rw [show (s.map fun p : ℕ × ℕ ↦ (ncGen p.2 : NC (MvPolynomial ℕ R))) =
      (s.map Prod.snd).map ncGen from by simp [List.map_map, Function.comp_def], prod_ncGen_eq_ite]
    split_ifs with hlen hred hred'
    · rw [ncSingle, Finsupp.single_apply, ite_eq_left_iff.mpr fun hne ↦ absurd hred.1 hne]
      simp [Function.comp_def]
    · rw [ncSingle, Finsupp.single_apply,
        ite_eq_right_iff.mpr fun heq ↦ absurd ⟨heq, by rw [← heq, hlen]⟩ hred, mul_zero]
    · exact absurd (by rw [hred'.1, hred'.2]) hlen
    · change _ * (0 : SymmInf →₀ MvPolynomial ℕ R) w = 0; rw [Finsupp.zero_apply, mul_zero]
  rw [hterm, ← List.sum_toFinset _ hnodup, ← Finset.sum_filter]

end FominStanleyNilCoxeter

end Papers.arxiv_2311_18099
