module

public import PaperLib.InformationTheory.Coding.CyclicIdempotent
public import PaperLib.NumberTheory.Cyclotomic.Coset
public import «Papers».arxiv_2306_14342.Defs

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Chen, "New Euclidean and Hermitian
   Self-Dual Cyclic Codes with Square-Root-Like Minimum Distances", arXiv:2306.14342 (v1),
   https://arxiv.org/abs/2306.14342. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.14342/README.md.
-/

/-!
# Cyclotomic Defining Sets and Duality Criteria for Cyclic Codes

This module formalizes the defining-set machinery from Section 3 of Hao Chen, *"New Euclidean and
Hermitian Self-Dual Cyclic Codes with Square-Root-Like Minimum Distances"* (`arXiv:2306.14342v1`):

1. Cyclotomic-closed defining sets `IsCyclotomicClosed`, defining-set inversions `negDefiningSet`
   (${\bf T}^{-1}$) and `negMulDefiningSet` (${\bf T}^{-q}$), and BCH defining sets
   `bchDefiningSet` ($C_1 \cup \cdots \cup C_{\delta - 1}$) (`main.tex:100,110`).
2. Canonical monic generator polynomials `genPolyOfDefiningSet` attached to $|F|$-cyclotomic
   closed defining sets over finite fields, with root and dimension formulas (`main.tex:100`).
3. Exact defining-set characterizations of Euclidean and Hermitian dual-containing cyclic codes:
   ${\bf C}$ is Euclidean dual-containing iff ${\bf T} \cap {\bf T}^{-1} = \emptyset$, and
   Hermitian dual-containing iff ${\bf T} \cap {\bf T}^{-q} = \emptyset$ (`main.tex:100`).
-/

public section

namespace Papers.arxiv_2306_14342

open Finset Module Polynomial TauCeti

/-! ### Cyclotomic-closed defining sets -/

section DefiningSets

/-- A subset $T \subseteq \mathbb{Z}/n\mathbb{Z}$ is **$l$-cyclotomic closed** if it contains the
$l$-cyclotomic coset of every element $x \in T$ (`main.tex:100`). -/
def IsCyclotomicClosed (n l : ℕ) (T : Finset (ZMod n)) : Prop :=
  ∀ x ∈ T, ZMod.cyclotomicCoset n l x ⊆ T

/-- Unfolding lemma for `IsCyclotomicClosed`. -/
theorem isCyclotomicClosed_def (n l : ℕ) (T : Finset (ZMod n)) :
    IsCyclotomicClosed n l T = ∀ x ∈ T, ZMod.cyclotomicCoset n l x ⊆ T := by rfl

/-- Characterization of `IsCyclotomicClosed`. -/
@[simp, grind =]
theorem isCyclotomicClosed_iff {n l : ℕ} {T : Finset (ZMod n)} :
    IsCyclotomicClosed n l T ↔ ∀ x ∈ T, ZMod.cyclotomicCoset n l x ⊆ T := Iff.rfl

/-- The empty set is $l$-cyclotomic closed. -/
theorem isCyclotomicClosed_empty (n l : ℕ) : IsCyclotomicClosed n l ∅ := by
  simp

/-- When $\gcd(l, n) = 1$, the complement of an $l$-cyclotomic closed set is $l$-cyclotomic closed
(`main.tex:100`). -/
theorem IsCyclotomicClosed.compl {n l : ℕ} [NeZero n] (hcop : l.Coprime n)
    {T : Finset (ZMod n)} (hT : IsCyclotomicClosed n l T) :
    IsCyclotomicClosed n l Tᶜ := by
  intro x hx y hy
  rw [Finset.mem_compl] at hx ⊢
  intro hyT
  have hx_mem : x ∈ ZMod.cyclotomicCoset n l y :=
    (ZMod.mem_cyclotomicCoset_comm hcop).mp hy
  exact hx (hT y hyT hx_mem)

/-- Negated defining set ${\bf T}^{-1} = \{-i : i \in {\bf T}\} \subseteq \mathbb{Z}/n\mathbb{Z}$
(`main.tex:100`). -/
def negDefiningSet (n : ℕ) (T : Finset (ZMod n)) : Finset (ZMod n) :=
  T.image (-·)

/-- Unfolding lemma for `negDefiningSet`. -/
theorem negDefiningSet_def (n : ℕ) (T : Finset (ZMod n)) :
    negDefiningSet n T = T.image (-·) := by rfl

/-- Membership in `negDefiningSet n T`. -/
@[simp, grind =]
theorem mem_negDefiningSet_iff {n : ℕ} {T : Finset (ZMod n)} {x : ZMod n} :
    x ∈ negDefiningSet n T ↔ -x ∈ T := by
  rw [negDefiningSet_def, Finset.mem_image]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, neg_neg]; exact hy,
    fun hx ↦ ⟨-x, hx, neg_neg x⟩⟩

/-- Scaled negated defining set
${\bf T}^{-q} = \{-qi : i \in {\bf T}\} \subseteq \mathbb{Z}/n\mathbb{Z}$
(`main.tex:100`). -/
def negMulDefiningSet (n q : ℕ) (T : Finset (ZMod n)) : Finset (ZMod n) :=
  T.image (fun i ↦ -(q : ZMod n) * i)

/-- Unfolding lemma for `negMulDefiningSet`. -/
theorem negMulDefiningSet_def (n q : ℕ) (T : Finset (ZMod n)) :
    negMulDefiningSet n q T = T.image (fun i ↦ -(q : ZMod n) * i) := by rfl

/-- Membership in `negMulDefiningSet n q T`. -/
@[simp, grind =]
theorem mem_negMulDefiningSet_iff {n q : ℕ} {T : Finset (ZMod n)} {x : ZMod n} :
    x ∈ negMulDefiningSet n q T ↔ ∃ i ∈ T, -(q : ZMod n) * i = x :=
  Finset.mem_image

/-- If $T$ is $l$-cyclotomic closed, then ${\bf T}^{-1}$ is $l$-cyclotomic closed. -/
theorem IsCyclotomicClosed.negDefiningSet {n l : ℕ} [NeZero n]
    {T : Finset (ZMod n)} (hT : IsCyclotomicClosed n l T) :
    IsCyclotomicClosed n l (negDefiningSet n T) := by
  intro x hx y hy
  rw [mem_negDefiningSet_iff] at hx ⊢
  rcases ZMod.mem_cyclotomicCoset.mp hy with ⟨k, rfl⟩
  have hneg : -(x * (l : ZMod n) ^ k) = (-x) * (l : ZMod n) ^ k := by ring
  rw [hneg]
  exact hT (-x) hx (ZMod.mem_cyclotomicCoset.mpr ⟨k, rfl⟩)

/-- If $T$ is $l$-cyclotomic closed, then ${\bf T}^{-q}$ is $l$-cyclotomic closed. -/
theorem IsCyclotomicClosed.negMulDefiningSet {n l : ℕ} [NeZero n] (q : ℕ)
    {T : Finset (ZMod n)} (hT : IsCyclotomicClosed n l T) :
    IsCyclotomicClosed n l (negMulDefiningSet n q T) := by
  intro x hx y hy
  rcases mem_negMulDefiningSet_iff.mp hx with ⟨i, hi, rfl⟩
  rw [ZMod.cyclotomicCoset_mul_left, Finset.mem_image] at hy
  rcases hy with ⟨z, hz, rfl⟩
  exact mem_negMulDefiningSet_iff.mpr ⟨z, hT i hi hz, rfl⟩

/-- The BCH defining set
$C_1 \cup C_2 \cup \cdots \cup C_{\delta - 1} \subseteq \mathbb{Z}/n\mathbb{Z}$
(`main.tex:110`). -/
def bchDefiningSet (n l δ : ℕ) : Finset (ZMod n) :=
  (Finset.Ico 1 δ).biUnion (fun i ↦ ZMod.cyclotomicCoset n l (i : ZMod n))

/-- Unfolding lemma for `bchDefiningSet`. -/
theorem bchDefiningSet_def (n l δ : ℕ) :
    bchDefiningSet n l δ =
      (Finset.Ico 1 δ).biUnion (fun i ↦ ZMod.cyclotomicCoset n l (i : ZMod n)) := by rfl

/-- Membership in `bchDefiningSet n l δ`. -/
@[simp, grind =]
theorem mem_bchDefiningSet_iff {n l δ : ℕ} {x : ZMod n} :
    x ∈ bchDefiningSet n l δ ↔ ∃ i ∈ Finset.Ico 1 δ, x ∈ ZMod.cyclotomicCoset n l (i : ZMod n) :=
  Finset.mem_biUnion

/-- Every residue `(i : ZMod n)` with `1 ≤ i < δ` lies in `bchDefiningSet n l δ`. -/
theorem natCast_mem_bchDefiningSet {n l δ : ℕ} [NeZero n] {i : ℕ} (hi1 : 1 ≤ i) (hiδ : i < δ) :
    (i : ZMod n) ∈ bchDefiningSet n l δ :=
  mem_bchDefiningSet_iff.mpr
    ⟨i, Finset.mem_Ico.mpr ⟨hi1, hiδ⟩, ZMod.self_mem_cyclotomicCoset n l (i : ZMod n)⟩

/-- When $\gcd(l, n) = 1$, `bchDefiningSet n l δ` is $l$-cyclotomic closed. -/
theorem isCyclotomicClosed_bchDefiningSet {n l : ℕ} [NeZero n] (hcop : l.Coprime n) (δ : ℕ) :
    IsCyclotomicClosed n l (bchDefiningSet n l δ) := by
  intro x hx y hy
  rcases mem_bchDefiningSet_iff.mp hx with ⟨i, hi, hxi⟩
  have hcos : ZMod.cyclotomicCoset n l x = ZMod.cyclotomicCoset n l (i : ZMod n) :=
    ZMod.cyclotomicCoset_eq_of_mem hcop hxi
  exact mem_bchDefiningSet_iff.mpr ⟨i, hi, hcos ▸ hy⟩

end DefiningSets

/-! ### Canonical generator polynomials and defining-set duality criteria -/

noncomputable section GeneratorPolynomialFromDefiningSet

/-- The canonical monic generator polynomial $g_{\bf T}(X) \in F[X]$ whose roots in an algebraic
extension $E/F$ are $\{\alpha^{\widetilde{j}} : j \in {\bf T}\}$ for an $|F|$-cyclotomic closed
defining set ${\bf T} \subseteq \mathbb{Z}/n\mathbb{Z}$
(`main.tex:100`). -/
def genPolyOfDefiningSet (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] {n : ℕ} [NeZero n]
    (α : E) (T : Finset (ZMod n)) : F[X] :=
  ∏ C ∈ (T.image (ZMod.cyclotomicCoset n (Fintype.card F))).attach,
    minpoly F (α ^ ((C.1.image ZMod.val).min' (by
      rcases Finset.mem_image.mp C.2 with ⟨x, _, hxC⟩
      rw [← hxC]
      exact ⟨x.val, Finset.mem_image_of_mem _
        (ZMod.self_mem_cyclotomicCoset n (Fintype.card F) x)⟩)))

/-- Unfolding lemma for `genPolyOfDefiningSet`. -/
theorem genPolyOfDefiningSet_def (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] {n : ℕ} [NeZero n]
    (α : E) (T : Finset (ZMod n)) :
    genPolyOfDefiningSet F α T =
      ∏ C ∈ (T.image (ZMod.cyclotomicCoset n (Fintype.card F))).attach,
        minpoly F (α ^ ((C.1.image ZMod.val).min' (by
          rcases Finset.mem_image.mp C.2 with ⟨x, _, hxC⟩
          rw [← hxC]
          exact ⟨x.val, Finset.mem_image_of_mem _
            (ZMod.self_mem_cyclotomicCoset n (Fintype.card F) x)⟩))) := by rfl

/-- `genPolyOfDefiningSet F α T` is monic over any algebraic extension `E/F`. -/
theorem genPolyOfDefiningSet_monic (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] {n : ℕ} [NeZero n]
    (α : E) (T : Finset (ZMod n)) :
    (genPolyOfDefiningSet F α T).Monic := by
  rw [genPolyOfDefiningSet_def]
  refine monic_prod_of_monic _ _ fun C _ ↦ ?_
  exact minpoly.monic (Algebra.IsIntegral.isIntegral _)

/-- Over an algebraic extension $E/F$ with a primitive $n$-th root of unity $\alpha \in E$,
when $\gcd(|F|, n) = 1$ and ${\bf T}$ is $|F|$-cyclotomic closed, $g_{\bf T}(X)$ splits in $E[X]$
as $\prod_{j \in {\bf T}} (X - \alpha^{\widetilde{j}})$
(`main.tex:100`). -/
theorem map_genPolyOfDefiningSet_eq_prod (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] {n : ℕ} [NeZero n]
    (hcop : (Fintype.card F).Coprime n) {α : E} (hα : IsPrimitiveRoot α n)
    {T : Finset (ZMod n)} (hT : IsCyclotomicClosed n (Fintype.card F) T) :
    (genPolyOfDefiningSet F α T).map (algebraMap F E) =
      ∏ j ∈ T, ((Polynomial.X : E[X]) - Polynomial.C (α ^ j.val)) := by
  let S := T.image (ZMod.cyclotomicCoset n (Fintype.card F))
  have hS_disj : (S : Set (Finset (ZMod n))).PairwiseDisjoint id := by
    intro C₁ hC₁ C₂ hC₂ hne
    rcases Finset.mem_image.mp hC₁ with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.mp hC₂ with ⟨x₂, _, rfl⟩
    exact (ZMod.cyclotomicCoset_eq_or_disjoint hcop x₁ x₂).resolve_left hne
  have hS_union : S.biUnion id = T := by
    ext x
    simp only [S, Finset.mem_biUnion, Finset.mem_image, id_eq]
    refine ⟨?_, fun hx ↦ ⟨ZMod.cyclotomicCoset n (Fintype.card F) x, ⟨x, hx, rfl⟩,
      ZMod.self_mem_cyclotomicCoset n (Fintype.card F) x⟩⟩
    rintro ⟨_, ⟨y, hy, rfl⟩, hxy⟩
    exact hT y hy hxy
  have hprod_attach :
      (∏ C ∈ S.attach,
        (minpoly F (α ^ ((C.1.image ZMod.val).min' (by
          rcases Finset.mem_image.mp C.2 with ⟨x, _, hxC⟩
          rw [← hxC]
          exact ⟨x.val, Finset.mem_image_of_mem _
            (ZMod.self_mem_cyclotomicCoset n (Fintype.card F) x)⟩)))).map (algebraMap F E)) =
        ∏ C ∈ S.attach, ∏ j ∈ C.1, ((Polynomial.X : E[X]) - Polynomial.C (α ^ j.val)) := by
    refine Finset.prod_congr rfl fun C _ ↦ ?_
    have hmin_mem_img := Finset.min'_mem (C.1.image ZMod.val) (by
      rcases Finset.mem_image.mp C.2 with ⟨x, _, hxC⟩
      rw [← hxC]
      exact ⟨x.val, Finset.mem_image_of_mem _
        (ZMod.self_mem_cyclotomicCoset n (Fintype.card F) x)⟩)
    rcases Finset.mem_image.mp hmin_mem_img with ⟨r, hrC, hrval⟩
    rcases Finset.mem_image.mp C.2 with ⟨x, _, hxC⟩
    have hcos_eq : ZMod.cyclotomicCoset n (Fintype.card F) r = C.1 := by
      rw [← hxC] at hrC ⊢
      exact ZMod.cyclotomicCoset_eq_of_mem hcop hrC
    rw [← hrval, ZMod.map_minpoly_pow_val_eq_prod_cyclotomicCoset F hα r, hcos_eq]
  calc (genPolyOfDefiningSet F α T).map (algebraMap F E)
      = ∏ C ∈ S.attach,
          (minpoly F (α ^ ((C.1.image ZMod.val).min' (by
            rcases Finset.mem_image.mp C.2 with ⟨x, _, hxC⟩
            rw [← hxC]
            exact ⟨x.val, Finset.mem_image_of_mem _
              (ZMod.self_mem_cyclotomicCoset n (Fintype.card F) x)⟩)))).map (algebraMap F E) := by
        rw [genPolyOfDefiningSet_def]
        exact Polynomial.map_prod (algebraMap F E) _ _
    _ = ∏ C ∈ S.attach, ∏ j ∈ C.1, ((Polynomial.X : E[X]) - Polynomial.C (α ^ j.val)) :=
        hprod_attach
    _ = ∏ C ∈ S, ∏ j ∈ C, ((Polynomial.X : E[X]) - Polynomial.C (α ^ j.val)) :=
        Finset.prod_attach S (fun C ↦ ∏ j ∈ C, ((Polynomial.X : E[X]) - Polynomial.C (α ^ j.val)))
    _ = ∏ j ∈ S.biUnion id, ((Polynomial.X : E[X]) - Polynomial.C (α ^ j.val)) :=
        (Finset.prod_biUnion hS_disj).symm
    _ = ∏ j ∈ T, ((Polynomial.X : E[X]) - Polynomial.C (α ^ j.val)) := by
        rw [hS_union]

/-- `genPolyOfDefiningSet F α T` divides `X ^ n - 1` whenever $\gcd(|F|, n) = 1$ and ${\bf T}$ is
$|F|$-cyclotomic closed (`main.tex:100`). -/
theorem genPolyOfDefiningSet_dvd_X_pow_sub_one (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] {n : ℕ} [NeZero n]
    (hcop : (Fintype.card F).Coprime n) {α : E} (hα : IsPrimitiveRoot α n)
    {T : Finset (ZMod n)} (hT : IsCyclotomicClosed n (Fintype.card F) T) :
    genPolyOfDefiningSet F α T ∣ (Polynomial.X ^ n - 1 : F[X]) :=
  dvd_X_pow_sub_one_of_map_eq_prod_roots hα T (genPolyOfDefiningSet_monic F α T)
    (map_genPolyOfDefiningSet_eq_prod F hcop hα hT)

/-- The degree of `genPolyOfDefiningSet F α T` equals `#T`. -/
theorem natDegree_genPolyOfDefiningSet (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] {n : ℕ} [NeZero n]
    (hcop : (Fintype.card F).Coprime n) {α : E} (hα : IsPrimitiveRoot α n)
    {T : Finset (ZMod n)} (hT : IsCyclotomicClosed n (Fintype.card F) T) :
    (genPolyOfDefiningSet F α T).natDegree = T.card := by
  rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap F E).injective,
    map_genPolyOfDefiningSet_eq_prod F hcop hα hT,
    natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]
  simp_rw [natDegree_X_sub_C]
  simp

/-- A power $\alpha^{\widetilde{j}}$ is a root of $g_{\bf T}$ if and only if $j \in {\bf T}$
(`main.tex:100`). -/
theorem aeval_pow_val_genPolyOfDefiningSet_eq_zero_iff (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] {n : ℕ} [NeZero n]
    (hcop : (Fintype.card F).Coprime n) {α : E} (hα : IsPrimitiveRoot α n)
    {T : Finset (ZMod n)} (hT : IsCyclotomicClosed n (Fintype.card F) T) (j : ZMod n) :
    aeval (α ^ j.val) (genPolyOfDefiningSet F α T) = 0 ↔ j ∈ T := by
  rw [aeval_def, ← eval_map, map_genPolyOfDefiningSet_eq_prod F hcop hα hT, eval_prod,
    Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨i, hiT, hi0⟩
    simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hi0
    have hij : j = i := ZMod.pow_val_injective hα hi0
    rwa [hij]
  · intro hjT
    exact ⟨j, hjT, by simp⟩

/-- The dimension of `cyclicCodeOfGenPoly n (genPolyOfDefiningSet F α T)` is $n - |{\bf T}|$
(`main.tex:48`). -/
theorem finrank_cyclicCodeOfGenPoly_genPolyOfDefiningSet (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] {n : ℕ} [NeZero n]
    (hcop : (Fintype.card F).Coprime n) {α : E} (hα : IsPrimitiveRoot α n)
    {T : Finset (ZMod n)} (hT : IsCyclotomicClosed n (Fintype.card F) T) :
    Module.finrank F (cyclicCodeOfGenPoly n (genPolyOfDefiningSet F α T)) = n - T.card := by
  rw [finrank_cyclicCodeOfGenPoly (genPolyOfDefiningSet_dvd_X_pow_sub_one F hcop hα hT),
    natDegree_genPolyOfDefiningSet F hcop hα hT]

private lemma eq_genPolyOfDefiningSet_of_map_eq_prod (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] {n : ℕ} [NeZero n]
    (hcop : (Fintype.card F).Coprime n) {α : E} (hα : IsPrimitiveRoot α n)
    {T : Finset (ZMod n)} (hT : IsCyclotomicClosed n (Fintype.card F) T)
    {g : F[X]}
    (hg_map : g.map (algebraMap F E) = ∏ j ∈ T, (Polynomial.X - Polynomial.C (α ^ j.val))) :
    g = genPolyOfDefiningSet F α T := by
  apply Polynomial.map_injective (algebraMap F E) (algebraMap F E).injective
  rw [hg_map, map_genPolyOfDefiningSet_eq_prod F hcop hα hT]

private lemma inv_pow_val_eq_pow_neg_val {E : Type*} [Field E] {n : ℕ} [NeZero n]
    {α : E} (hα : IsPrimitiveRoot α n) (j : ZMod n) :
    (α ^ j.val)⁻¹ = α ^ (-j).val := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← pow_add, hα.pow_eq_one_iff_dvd, ← ZMod.natCast_eq_zero_iff]
  push_cast
  simp

private lemma X_sub_C_inv_eq_neg_C_mul_reverse {E : Type*} [Field E] {c : E} (hc : c ≠ 0) :
    Polynomial.X - Polynomial.C c⁻¹ =
      Polynomial.C (-c⁻¹) * (Polynomial.X - Polynomial.C c).reverse := by
  have hrev : (Polynomial.X - Polynomial.C c).reverse = Polynomial.C (-c) * Polynomial.X + 1 := by
    have hdeg : (Polynomial.X - Polynomial.C c : E[X]).natDegree = 1 :=
      Polynomial.natDegree_X_sub_C c
    ext k
    rw [Polynomial.coeff_reverse, hdeg]
    rcases k with _ | _ | k
    · simp
    · have hrev1 : revAt 1 1 = 0 := by decide
      simp [hrev1, Polynomial.coeff_one]
    · have hgt : 1 < k + 2 := by omega
      rw [revAt_eq_self_of_lt hgt]
      have hdeg2 : (Polynomial.C (-c) * Polynomial.X + 1 : E[X]).natDegree ≤ 1 := by
        compute_degree!
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg2 hgt)]
  rw [hrev]
  ext k
  rcases k with _ | _ | k
  · simp
  · simp [Polynomial.coeff_one, inv_mul_cancel₀ hc]
  · have hdeg1 : (Polynomial.X - Polynomial.C c⁻¹ : E[X]).natDegree ≤ 1 := by compute_degree!
    have hdeg2 :
        (Polynomial.C (-c⁻¹) * (Polynomial.C (-c) * Polynomial.X + 1) : E[X]).natDegree ≤ 1 := by
      compute_degree!
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

private lemma reverse_prod_finset {ι E : Type*} [CommRing E] [IsDomain E]
    (s : Finset ι) (f : ι → E[X]) :
    (∏ i ∈ s, f i).reverse = ∏ i ∈ s, (f i).reverse := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext k
    rcases k with _ | k
    · have hrev0 : revAt 0 0 = 0 := by decide
      simp [Polynomial.coeff_reverse, Polynomial.natDegree_one, hrev0]
    · simp [Polynomial.coeff_reverse, Polynomial.natDegree_one,
        revAt_eq_self_of_lt (Nat.zero_lt_succ k)]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.reverse_mul_of_domain, ih]

/-- The Euclidean dual of `cyclicCodeOfGenPoly n (genPolyOfDefiningSet F α T)` is generated by
`genPolyOfDefiningSet F α (negDefiningSet n Tᶜ)`
(`main.tex:100`). -/
theorem euclideanDual_cyclicCodeOfGenPoly_genPolyOfDefiningSet (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] {n : ℕ} [NeZero n]
    (hcop : (Fintype.card F).Coprime n) {α : E} (hα : IsPrimitiveRoot α n)
    {T : Finset (ZMod n)} (hT : IsCyclotomicClosed n (Fintype.card F) T) :
    Submodule.euclideanDual (cyclicCodeOfGenPoly n (genPolyOfDefiningSet F α T)) =
      cyclicCodeOfGenPoly n (genPolyOfDefiningSet F α (negDefiningSet n Tᶜ)) := by
  let g := genPolyOfDefiningSet F α T
  let h := (Polynomial.X ^ n - 1 : F[X]) / g
  have hg_dvd : g ∣ Polynomial.X ^ n - 1 := genPolyOfDefiningSet_dvd_X_pow_sub_one F hcop hα hT
  have hmul : g * h = Polynomial.X ^ n - 1 :=
    EuclideanDomain.mul_div_cancel' (genPolyOfDefiningSet_monic F α T).ne_zero hg_dvd
  rw [euclideanDual_cyclicCodeOfGenPoly_of_dvd hg_dvd]
  change cyclicCodeOfGenPoly n h.reverse = _
  have hrev_lc_ne : h.reverse.leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.reverse_eq_zero.not.mpr
      (ne_zero_of_dvd_X_pow_sub_one ⟨g, by rw [mul_comm, hmul]⟩))
  let u : Fˣ := Units.mk0 h.reverse.leadingCoeff hrev_lc_ne
  have hmonic : (Polynomial.C (u⁻¹ : F) * h.reverse).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact inv_mul_cancel₀ hrev_lc_ne
  have hh_map : h.map (algebraMap F E) = ∏ j ∈ Tᶜ, (Polynomial.X - Polynomial.C (α ^ j.val)) := by
    have hmap_mul := congrArg (Polynomial.map (algebraMap F E)) hmul
    rw [Polynomial.map_mul, map_genPolyOfDefiningSet_eq_prod F hcop hα hT,
      show (Polynomial.X ^ n - 1 : F[X]).map (algebraMap F E) = (Polynomial.X ^ n - 1 : E[X]) by
        simp] at hmap_mul
    have hprod_all : (Polynomial.X ^ n - 1 : E[X]) =
        ∏ j : ZMod n, (Polynomial.X - Polynomial.C (α ^ j.val)) := by
      have hmon : (∏ z : ZMod n, (Polynomial.X - Polynomial.C (α ^ z.val))).Monic :=
        monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
      have hdeg : (∏ z : ZMod n, (Polynomial.X - Polynomial.C (α ^ z.val))).natDegree = n := by
        rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]
        simp_rw [natDegree_X_sub_C]
        simp
      have hdvd : (∏ z : ZMod n, (Polynomial.X - Polynomial.C (α ^ z.val))) ∣
          (Polynomial.X ^ n - 1 : E[X]) := by
        refine Finset.prod_dvd_of_coprime (fun a _ b _ hab ↦
          Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
            (sub_ne_zero.mpr ((ZMod.pow_val_injective hα).ne hab)))) fun z _ ↦ ?_
        rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, eval_one,
          ← pow_mul, mul_comm, pow_mul, hα.pow_eq_one, one_pow, sub_self]
      have hmonXn : (Polynomial.X ^ n - 1 : E[X]).Monic := by
        simpa only [C_1] using monic_X_pow_sub_C (1 : E) (NeZero.ne n)
      obtain ⟨q, hq⟩ := hdvd
      have hq_deg : q.natDegree = 0 := by
        have hd := congrArg natDegree hq
        rw [← C_1, natDegree_X_pow_sub_C,
          natDegree_mul hmon.ne_zero (fun h0 ↦ hmonXn.ne_zero (by simpa [h0] using hq)), hdeg] at hd
        omega
      have hq_lc : q.leadingCoeff = 1 := by
        have hlc := congrArg leadingCoeff hq
        rw [hmonXn.leadingCoeff, leadingCoeff_mul, hmon.leadingCoeff, one_mul] at hlc
        exact hlc.symm
      rw [hq, Polynomial.eq_C_of_natDegree_eq_zero hq_deg,
        show Polynomial.C (q.coeff 0) = (1 : E[X]) by
          simpa [Polynomial.leadingCoeff, hq_deg] using congrArg Polynomial.C hq_lc, mul_one]
    have hsplit_prod :
        (∏ j : ZMod n, (Polynomial.X - Polynomial.C (α ^ j.val))) =
          (∏ j ∈ T, (Polynomial.X - Polynomial.C (α ^ j.val))) *
            (∏ j ∈ Tᶜ, (Polynomial.X - Polynomial.C (α ^ j.val))) := by
      have hdisj_compl : Disjoint T Tᶜ :=
        Finset.disjoint_left.mpr fun _ hx hxc ↦ Finset.mem_compl.mp hxc hx
      rw [← Finset.prod_union hdisj_compl, Finset.union_compl]
    rw [hprod_all, hsplit_prod] at hmap_mul
    exact mul_left_cancel₀ (monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _).ne_zero hmap_mul
  have hrev_map :
      (Polynomial.C (u⁻¹ : F) * h.reverse).map (algebraMap F E) =
        ∏ j ∈ negDefiningSet n Tᶜ, (Polynomial.X - Polynomial.C (α ^ j.val)) := by
    have hprod_rev :
        ∏ j ∈ negDefiningSet n Tᶜ, (Polynomial.X - Polynomial.C (α ^ j.val)) =
          (∏ j ∈ Tᶜ, Polynomial.C (-(α ^ j.val)⁻¹)) *
            (∏ j ∈ Tᶜ, (Polynomial.X - Polynomial.C (α ^ j.val))).reverse := by
      rw [negDefiningSet_def, Finset.prod_image (fun _ _ _ _ h12 ↦ neg_injective h12)]
      have hterm :
          ∏ x ∈ Tᶜ, (Polynomial.X - Polynomial.C (α ^ (-x).val)) =
            ∏ x ∈ Tᶜ,
              (Polynomial.C (-(α ^ x.val)⁻¹) * (Polynomial.X - Polynomial.C (α ^ x.val)).reverse) :=
        Finset.prod_congr rfl fun x _ ↦ by
          rw [← inv_pow_val_eq_pow_neg_val hα x,
            X_sub_C_inv_eq_neg_C_mul_reverse (pow_ne_zero _ (hα.ne_zero (NeZero.ne n)))]
      rw [hterm, Finset.prod_mul_distrib, reverse_prod_finset]
    have hrev_h_map :
        h.reverse.map (algebraMap F E) =
          (∏ j ∈ Tᶜ, (Polynomial.X - Polynomial.C (α ^ j.val))).reverse := by
      rw [← hh_map]
      ext k
      simp [Polynomial.coeff_map, Polynomial.coeff_reverse,
        Polynomial.natDegree_map_eq_of_injective (algebraMap F E).injective]
    have hmon_rhs :
        (∏ j ∈ negDefiningSet n Tᶜ, (Polynomial.X - Polynomial.C (α ^ j.val))).Monic :=
      monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
    have hmon_lhs : ((Polynomial.C (u⁻¹ : F) * h.reverse).map (algebraMap F E)).Monic :=
      hmonic.map _
    have hconst_eq :
        Polynomial.C (algebraMap F E (u⁻¹ : F)) = ∏ j ∈ Tᶜ, Polynomial.C (-(α ^ j.val)⁻¹) := by
      have hprod_C : ∏ j ∈ Tᶜ, Polynomial.C (-(α ^ j.val)⁻¹) =
          Polynomial.C (∏ j ∈ Tᶜ, -(α ^ j.val)⁻¹) := by
        rw [map_prod]
      have hlc1 := hmon_lhs.leadingCoeff
      have hlc2 := hmon_rhs.leadingCoeff
      rw [Polynomial.map_mul, Polynomial.map_C, hrev_h_map] at hlc1
      rw [hprod_rev, hprod_C] at hlc2
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C] at hlc1 hlc2
      have hscalar :
          (algebraMap F E) (u⁻¹ : F) = ∏ j ∈ Tᶜ, -(α ^ j.val)⁻¹ := by
        calc (algebraMap F E) (u⁻¹ : F)
            = (algebraMap F E) (u⁻¹ : F) * ((∏ j ∈ Tᶜ, -(α ^ j.val)⁻¹) *
                (∏ j ∈ Tᶜ, (Polynomial.X - Polynomial.C (α ^ j.val))).reverse.leadingCoeff) := by
              rw [hlc2, mul_one]
          _ = (∏ j ∈ Tᶜ, -(α ^ j.val)⁻¹) * ((algebraMap F E) (u⁻¹ : F) *
                (∏ j ∈ Tᶜ, (Polynomial.X - Polynomial.C (α ^ j.val))).reverse.leadingCoeff) := by
              ring
          _ = ∏ j ∈ Tᶜ, -(α ^ j.val)⁻¹ := by rw [hlc1, mul_one]
      rw [hprod_C, hscalar]
    rw [Polynomial.map_mul, Polynomial.map_C, hconst_eq, hrev_h_map, hprod_rev]
  have heq_poly : Polynomial.C (u⁻¹ : F) * h.reverse =
      genPolyOfDefiningSet F α (negDefiningSet n Tᶜ) :=
    eq_genPolyOfDefiningSet_of_map_eq_prod F hcop hα (hT.compl hcop).negDefiningSet hrev_map
  rw [← cyclicCodeOfGenPoly_C_mul_unit n u⁻¹ h.reverse]
  simpa only [Units.val_inv_eq_inv_val] using congrArg (cyclicCodeOfGenPoly n) heq_poly

/-- **Defining-set criterion for Euclidean dual-containing cyclic codes**
(`main.tex:100`):
a cyclic code with defining set ${\bf T}$ is Euclidean dual-containing if and only if
${\bf T} \cap {\bf T}^{-1} = \emptyset$. -/
theorem isEuclideanDualContaining_cyclicCodeOfGenPoly_genPolyOfDefiningSet_iff
    (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] {n : ℕ} [NeZero n]
    (hcop : (Fintype.card F).Coprime n) {α : E} (hα : IsPrimitiveRoot α n)
    {T : Finset (ZMod n)} (hT : IsCyclotomicClosed n (Fintype.card F) T) :
    IsEuclideanDualContaining (cyclicCodeOfGenPoly n (genPolyOfDefiningSet F α T)) ↔
      Disjoint T (negDefiningSet n T) := by
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · have hemp : genPolyOfDefiningSet F α (∅ : Finset (ZMod n)) = 1 := by
      rw [genPolyOfDefiningSet_def]
      exact Finset.prod_eq_one fun C hC ↦ absurd C.2 (by simp)
    rw [isEuclideanDualContaining_iff, hemp, cyclicCodeOfGenPoly_one]
    exact ⟨fun _ ↦ Finset.disjoint_empty_left _, fun _ ↦ le_top⟩
  rw [isEuclideanDualContaining_iff,
    euclideanDual_cyclicCodeOfGenPoly_genPolyOfDefiningSet F hcop hα hT]
  have hT_dual : IsCyclotomicClosed n (Fintype.card F) (negDefiningSet n Tᶜ) :=
    (hT.compl hcop).negDefiningSet
  have hdeg_lt : (genPolyOfDefiningSet F α (negDefiningSet n Tᶜ)).natDegree < n := by
    rw [natDegree_genPolyOfDefiningSet F hcop hα hT_dual]
    have hcompl_lt : Tᶜ.card < n := by
      have hc := Finset.card_compl_add_card T
      rw [ZMod.card] at hc
      have hpos := Finset.card_pos.mpr hTne
      omega
    exact lt_of_le_of_lt (Finset.card_image_le) hcompl_lt
  constructor
  · intro hsub
    rw [Finset.disjoint_left]
    intro x hxT hxneg
    have h_dvd : genPolyOfDefiningSet F α T ∣ genPolyOfDefiningSet F α (negDefiningSet n Tᶜ) := by
      have h_poly_mem :
          polyToCodeword n (genPolyOfDefiningSet F α (negDefiningSet n Tᶜ)) ∈
            cyclicCodeOfGenPoly n (genPolyOfDefiningSet F α T) := by
        apply hsub
        rw [mem_cyclicCodeOfGenPoly, codewordToPoly_polyToCodeword_of_natDegree_lt hdeg_lt]
      rwa [mem_cyclicCodeOfGenPoly, codewordToPoly_polyToCodeword_of_natDegree_lt hdeg_lt] at
        h_poly_mem
    have hroot := (aeval_pow_val_genPolyOfDefiningSet_eq_zero_iff F hcop hα hT x).mpr hxT
    have hroot2 : aeval (α ^ x.val) (genPolyOfDefiningSet F α (negDefiningSet n Tᶜ)) = 0 := by
      obtain ⟨q, hq⟩ := h_dvd
      rw [hq, map_mul, hroot, zero_mul]
    rw [aeval_pow_val_genPolyOfDefiningSet_eq_zero_iff F hcop hα hT_dual x] at hroot2
    rw [mem_negDefiningSet_iff, Finset.mem_compl] at hroot2
    exact hroot2 (mem_negDefiningSet_iff.mp hxneg)
  · intro hdisj
    have hsub_set : T ⊆ negDefiningSet n Tᶜ := by
      intro x hxT
      rw [mem_negDefiningSet_iff, Finset.mem_compl]
      intro hxneg
      exact Finset.disjoint_left.mp hdisj hxT (mem_negDefiningSet_iff.mpr hxneg)
    refine cyclicCodeOfGenPoly_antitone ?_
    rw [← Polynomial.map_dvd_map (algebraMap F E) (algebraMap F E).injective
      (genPolyOfDefiningSet_monic F α T),
      map_genPolyOfDefiningSet_eq_prod F hcop hα hT,
      map_genPolyOfDefiningSet_eq_prod F hcop hα hT_dual]
    exact Finset.prod_dvd_prod_of_subset T (negDefiningSet n Tᶜ) _ hsub_set

/-- **Defining-set criterion for Hermitian dual-containing cyclic codes**
(`main.tex:100`):
over a finite field $F$ with $|F| = q^2$, a cyclic code with defining set ${\bf T}$ is Hermitian
dual-containing if and only if ${\bf T} \cap {\bf T}^{-q} = \emptyset$. -/
theorem isHermitianDualContaining_cyclicCodeOfGenPoly_genPolyOfDefiningSet_iff
    (F : Type*) [Field F] [Fintype F] {q : ℕ} (hq : Nat.card F = q ^ 2)
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] {n : ℕ} [NeZero n]
    (hcop : (q ^ 2).Coprime n) {α : E} (hα : IsPrimitiveRoot α n)
    {T : Finset (ZMod n)} (hT : IsCyclotomicClosed n (q ^ 2) T) :
    IsHermitianDualContaining q hq
        (cyclicCodeOfGenPoly n (genPolyOfDefiningSet F α T)) ↔
      Disjoint T (negMulDefiningSet n q T) := by
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · have hemp : genPolyOfDefiningSet F α (∅ : Finset (ZMod n)) = 1 := by
      rw [genPolyOfDefiningSet_def]
      exact Finset.prod_eq_one fun C hC ↦ absurd C.2 (by simp)
    rw [isHermitianDualContaining_iff, hemp, cyclicCodeOfGenPoly_one]
    exact ⟨fun _ ↦ Finset.disjoint_empty_left _, fun _ ↦ le_top⟩
  have hcardF : Fintype.card F = q ^ 2 := by rw [← Nat.card_eq_fintype_card, hq]
  have hcopF : (Fintype.card F).Coprime n := hcardF ▸ hcop
  have hTF : IsCyclotomicClosed n (Fintype.card F) T := hcardF ▸ hT
  have hq_cop : q.Coprime n := (Nat.coprime_pow_left_iff (by decide : 0 < 2) q n).mp hcop
  have hp_prime : Nat.Prime (ringChar F) := CharP.char_is_prime F (ringChar F)
  have hp_fact : Fact (Nat.Prime (ringChar F)) := ⟨hp_prime⟩
  have hcharE : CharP E (ringChar F) := charP_of_injective_algebraMap (algebraMap F E).injective _
  have hq_pow_char : ∃ r : ℕ, q = (ringChar F) ^ r := by
    obtain ⟨k, _, hk⟩ := FiniteField.card F (ringChar F)
    rw [hcardF] at hk
    have hdvd_pow : q ∣ (ringChar F) ^ (k : ℕ) := ⟨q, by linarith [sq q]⟩
    rcases (Nat.dvd_prime_pow hp_prime).mp hdvd_pow with ⟨r, _, hr⟩
    exact ⟨r, hr⟩
  have hfro_add : ∀ x y : E, (x + y) ^ q = x ^ q + y ^ q := by
    obtain ⟨r, hr⟩ := hq_pow_char
    intro x y
    rw [hr]
    have h1 : ∀ a b : E, (a + b) ^ ringChar F = a ^ ringChar F + b ^ ringChar F :=
      fun a b ↦ add_pow_char a b (ringChar F)
    clear hr
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, h1]
  have hfro_sum : ∀ (f : Fin n → E),
      (∑ i : Fin n, f i) ^ q = ∑ i : Fin n, (f i) ^ q := by
    intro f
    suffices hgen : ∀ (s : Finset (Fin n)), (∑ i ∈ s, f i) ^ q = ∑ i ∈ s, (f i) ^ q from
      hgen Finset.univ
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [FiniteField.ne_zero_of_natCard_eq_sq hq]
    | insert a s ha ih => rw [Finset.sum_insert ha, hfro_add, ih, Finset.sum_insert ha]
  have haeval_poly : ∀ (w : Fin n → F) (x : E),
      aeval x (codewordToPoly w) = ∑ i : Fin n, algebraMap F E (w i) * x ^ (i : ℕ) := by
    intro w x
    change aeval x (∑ i : Fin n, Polynomial.monomial (i : ℕ) (w i)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.aeval_monomial]
  have haeval_q : ∀ (v : Fin n → F) (j : ZMod n),
      aeval (α ^ (-(q : ZMod n) * j).val) (codewordToPoly v) = 0 ↔
        aeval (α ^ (-j).val) (codewordToPoly (fun i ↦ v i ^ q)) = 0 := by
    intro v j
    have hpow_mod : ∀ k : ℕ, α ^ k = α ^ (k % n) := fun k ↦ by
      conv_lhs => rw [← Nat.mod_add_div k n]
      rw [pow_add, pow_mul, hα.pow_eq_one, one_pow, mul_one]
    have hpow_eq : α ^ (-(q : ZMod n) * j).val = (α ^ (-j).val) ^ q := by
      rw [← pow_mul, hpow_mod (-(q : ZMod n) * j).val, hpow_mod ((-j).val * q)]
      congr 1
      refine (ZMod.natCast_eq_natCast_iff' _ _ n).mp ?_
      rw [ZMod.natCast_zmod_val (-(q : ZMod n) * j), Nat.cast_mul, ZMod.natCast_zmod_val (-j)]
      ring
    rw [haeval_poly, haeval_poly, hpow_eq]
    have hsum_eq :
        (∑ i : Fin n, algebraMap F E (v i) * ((α ^ (-j).val) ^ q) ^ (i : ℕ)) =
          (∑ i : Fin n, algebraMap F E (v i ^ q) * (α ^ (-j).val) ^ (i : ℕ)) ^ q := by
      rw [hfro_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hvq : (v i ^ q) ^ q = v i := by
        rw [← pow_mul, ← sq, ← hcardF, FiniteField.pow_card]
      calc (algebraMap F E) (v i) * ((α ^ (-j).val) ^ q) ^ (i : ℕ)
          = (algebraMap F E) ((v i ^ q) ^ q) * ((α ^ (-j).val) ^ (i : ℕ)) ^ q := by
            rw [hvq, ← pow_mul, mul_comm q (i : ℕ), pow_mul]
        _ = ((algebraMap F E) (v i ^ q) * (α ^ (-j).val) ^ (i : ℕ)) ^ q := by
            rw [map_pow, mul_pow]
    rw [hsum_eq, pow_eq_zero_iff (FiniteField.ne_zero_of_natCard_eq_sq hq), eq_comm]
  let g := genPolyOfDefiningSet F α T
  have hmem_dual : ∀ v : Fin n → F,
      v ∈ (cyclicCodeOfGenPoly n g).hermitianDual q hq ↔
        ∀ j ∈ Tᶜ, aeval (α ^ (-(q : ZMod n) * j).val) (codewordToPoly v) = 0 := by
    intro v
    rw [hermitianDual_eq_qPowerCode_euclideanDual hq, mem_qPowerCode_iff,
      euclideanDual_cyclicCodeOfGenPoly_genPolyOfDefiningSet F hcopF hα hTF,
      mem_cyclicCodeOfGenPoly,
      ← Polynomial.map_dvd_map (algebraMap F E) (algebraMap F E).injective
        (genPolyOfDefiningSet_monic F α (negDefiningSet n Tᶜ)),
      map_genPolyOfDefiningSet_eq_prod F hcopF hα (hTF.compl hcopF).negDefiningSet]
    constructor
    · intro hdvd j hj
      have hroot : (X - C (α ^ (-j).val)) ∣
          (codewordToPoly (fun i ↦ v i ^ q)).map (algebraMap F E) :=
        (Finset.dvd_prod_of_mem _ (mem_negDefiningSet_iff.mpr (by simpa using hj))).trans hdvd
      rw [dvd_iff_isRoot, IsRoot.def, eval_map, ← aeval_def] at hroot
      exact (haeval_q v j).mpr hroot
    · intro hroots
      refine Finset.prod_dvd_of_coprime (fun a _ b _ hab ↦
        Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
          (sub_ne_zero.mpr ((ZMod.pow_val_injective hα).ne hab)))) fun k hk ↦ ?_
      rw [mem_negDefiningSet_iff] at hk
      rw [dvd_iff_isRoot, IsRoot.def, eval_map, ← aeval_def]
      have h1 := (haeval_q v (-k)).mp (hroots (-k) hk)
      simpa [neg_neg] using h1
  have hdeg_lt :
      (genPolyOfDefiningSet F α (negMulDefiningSet n q Tᶜ)).natDegree < n := by
    rw [natDegree_genPolyOfDefiningSet F hcopF hα ((hTF.compl hcopF).negMulDefiningSet q)]
    have hcompl_lt : Tᶜ.card < n := by
      have hc := Finset.card_compl_add_card T
      rw [ZMod.card] at hc
      have hpos := Finset.card_pos.mpr hTne
      omega
    exact lt_of_le_of_lt Finset.card_image_le hcompl_lt
  rw [isHermitianDualContaining_iff]
  constructor
  · intro hsub
    rw [Finset.disjoint_left]
    intro x hxT hxneg
    rcases mem_negMulDefiningSet_iff.mp hxneg with ⟨y, hyT, hyx⟩
    have h_in_dual :
        polyToCodeword n (genPolyOfDefiningSet F α (negMulDefiningSet n q Tᶜ)) ∈
          (cyclicCodeOfGenPoly n g).hermitianDual q hq := by
      rw [hmem_dual]
      intro j hj
      rw [codewordToPoly_polyToCodeword_of_natDegree_lt hdeg_lt,
        aeval_pow_val_genPolyOfDefiningSet_eq_zero_iff F hcopF hα
          ((hTF.compl hcopF).negMulDefiningSet q)]
      exact mem_negMulDefiningSet_iff.mpr ⟨j, hj, rfl⟩
    have h_in_code := hsub h_in_dual
    rw [mem_cyclicCodeOfGenPoly, codewordToPoly_polyToCodeword_of_natDegree_lt hdeg_lt] at h_in_code
    obtain ⟨p, hp⟩ := h_in_code
    have hroot :
        aeval (α ^ x.val) (genPolyOfDefiningSet F α (negMulDefiningSet n q Tᶜ)) = 0 := by
      rw [hp, map_mul,
        (aeval_pow_val_genPolyOfDefiningSet_eq_zero_iff F hcopF hα hTF x).mpr hxT, zero_mul]
    rw [aeval_pow_val_genPolyOfDefiningSet_eq_zero_iff F hcopF hα
      ((hTF.compl hcopF).negMulDefiningSet q)] at hroot
    rcases mem_negMulDefiningSet_iff.mp hroot with ⟨z, hz, hzx⟩
    have hu : IsUnit (-(q : ZMod n)) := ((ZMod.isUnit_iff_coprime q n).mpr hq_cop).neg
    have hyz : y = z := hu.mul_right_injective (hyx.trans hzx.symm)
    exact Finset.mem_compl.mp (hyz ▸ hz) hyT
  · intro hdisj v hv
    rw [hmem_dual] at hv
    rw [mem_cyclicCodeOfGenPoly,
      ← Polynomial.map_dvd_map (algebraMap F E) (algebraMap F E).injective
        (genPolyOfDefiningSet_monic F α T),
      map_genPolyOfDefiningSet_eq_prod F hcopF hα hTF]
    refine Finset.prod_dvd_of_coprime (fun a _ b _ hab ↦
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
        (sub_ne_zero.mpr ((ZMod.pow_val_injective hα).ne hab)))) fun x hxT ↦ ?_
    rw [dvd_iff_isRoot, IsRoot.def, eval_map, ← aeval_def]
    have hu : IsUnit (-(q : ZMod n)) := ((ZMod.isUnit_iff_coprime q n).mpr hq_cop).neg
    have h1 : (hu.unit : ZMod n) * (hu.unit⁻¹ : (ZMod n)ˣ) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hmul_x : -(q : ZMod n) * ((hu.unit⁻¹ : (ZMod n)ˣ) * x) = x :=
      (congrArg (· * ((hu.unit⁻¹ : (ZMod n)ˣ) * x)) hu.unit_spec).symm.trans
        (by rw [← mul_assoc, h1, one_mul])
    rw [← hmul_x]
    exact hv ((hu.unit⁻¹ : (ZMod n)ˣ) * x) (by
      rw [Finset.mem_compl]
      intro hjT
      exact Finset.disjoint_left.mp hdisj hxT (mem_negMulDefiningSet_iff.mpr ⟨_, hjT, hmul_x⟩))

end GeneratorPolynomialFromDefiningSet

end Papers.arxiv_2306_14342
