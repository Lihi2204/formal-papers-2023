module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihai-Silviu Lazorec, "Some density results
   involving the average order of a finite group", arXiv:2303.04886,
   https://arxiv.org/abs/2303.04886, DOI: https://doi.org/10.1080/00927872.2023.2189962.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.ElementOrderSum.AverageOrder
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Average-Order Ratio Density (`arXiv:2303.04886`)

Core definitions, group-class predicates ($\mathcal{F}$, $\mathcal{N}$, $\mathcal{A}$,
$\mathcal{P}$), the average-order ratio set $O_{\mathcal{C}}$ and its reciprocal variant,
universe-lifting transfer lemmas, elementary inclusion bounds, and 1-indexed prime-power
elementary abelian products $\prod_{n \in I} C_{p_n}^m$ for Mihai-Silviu Lazorec,
*Some density results involving the average order of a finite group* (`arXiv:2303.04886`).

## Main declarations

* `Papers.arxiv_2303_04886.avgOrderRatioSet`: the ratio set
  $O_{\mathcal{C}} = \{ o(G) / o(H) \mid G \in \mathcal{C},\; H \le G \} \subseteq \mathbb{R}$.
* `Papers.arxiv_2303_04886.FiniteGroupClass`,
  `Papers.arxiv_2303_04886.FiniteNilpotentClass`,
  `Papers.arxiv_2303_04886.FiniteAbelianClass`,
  `Papers.arxiv_2303_04886.FinitePGroupClass`: classes $\mathcal{F}$, $\mathcal{N}$,
  $\mathcal{A}$, and $\mathcal{P}$ of finite groups.
* `Papers.arxiv_2303_04886.invAvgOrderRatioSet`: reciprocal ratio set
  $\{ o(H) / o(G) \mid G \in \mathcal{C},\; H \le G \}$.
* `Papers.arxiv_2303_04886.nthPrime`, `Papers.arxiv_2303_04886.ElemAbelianPrimePow`,
  `Papers.arxiv_2303_04886.elemAbelianPrimeProdRatio`,
  `Papers.arxiv_2303_04886.elemAbelianRatioSet`: 1-indexed primes $p_n$ ($p_1 = 2$) and
  elementary abelian prime-product ratios used in the density arguments.

## Source correspondence

* Abstract and Section 1 (`main.tex:58,77-81,105,209`):
  `avgOrderRatioSet`, `FiniteGroupClass`, `FiniteNilpotentClass`, `FiniteAbelianClass`,
  `FinitePGroupClass`.
* Section 2 (`main.tex:103,139-141,147-149,176-178`):
  `invAvgOrderRatioSet`, `nthPrime`, `ElemAbelianPrimePow`, `elemAbelianPrimeProdRatio`,
  `elemAbelianRatioSet`.
-/

public section

namespace Papers.arxiv_2303_04886

open scoped Finset

universe u v

/-! ### Classes of Finite Groups and Average-Order Ratio Sets -/

section ClassesAndRatioSets

/-- Predicate type for a class of finite groups in universe `u`. -/
abbrev FiniteGroupPred : Type (u + 1) :=
  ∀ (G : Type u) [Group G] [Finite G], Prop

/-- Class $\mathcal{F}$ of all finite groups. -/
abbrev FiniteGroupClass : FiniteGroupPred.{u} :=
  fun _ _ _ ↦ True

/-- Class $\mathcal{N}$ of all finite nilpotent groups. -/
abbrev FiniteNilpotentClass : FiniteGroupPred.{u} :=
  fun G _ _ ↦ Group.IsNilpotent G

/-- Class $\mathcal{A}$ of all finite abelian groups. -/
abbrev FiniteAbelianClass : FiniteGroupPred.{u} :=
  fun G _ _ ↦ IsMulCommutative G

/-- Class $\mathcal{P}$ of all finite $p$-groups (for some prime $p$). -/
def FinitePGroupClass : FiniteGroupPred.{u} :=
  fun G _ _ ↦ ∃ p : ℕ, p.Prime ∧ IsPGroup p G

/-- Unfolding lemma for `FinitePGroupClass`. -/
theorem finitePGroupClass_def (G : Type u) [Group G] [Finite G] :
    FinitePGroupClass G ↔ ∃ p : ℕ, p.Prime ∧ IsPGroup p G := by rfl

/-- Every finite $p$-group is nilpotent ($\mathcal{P} \subseteq \mathcal{N}$). -/
theorem finiteNilpotent_of_finitePGroup {G : Type u} [Group G] [Finite G]
    (hG : FinitePGroupClass G) : FiniteNilpotentClass G := by
  rcases hG with ⟨p, hp, hP⟩
  have : Fact p.Prime := ⟨hp⟩
  exact hP.isNilpotent

/-- Every finite abelian group is nilpotent ($\mathcal{A} \subseteq \mathcal{N}$). -/
theorem finiteNilpotent_of_finiteAbelian {G : Type u} [Group G] [Finite G]
    (hG : FiniteAbelianClass G) : FiniteNilpotentClass G := by
  let _ : CommGroup G := { ‹Group G› with mul_comm := hG.is_comm.comm }
  infer_instance

/-- The average-order ratio set
$O_{\mathcal{C}} = \{ o(G) / o(H) \mid G \in \mathcal{C},\; H \le G \} \subseteq \mathbb{R}$. -/
def avgOrderRatioSet (C : FiniteGroupPred.{u}) : Set ℝ :=
  { r : ℝ | ∃ (G : Type u) (_ : Group G) (_ : Finite G),
    C G ∧ ∃ H : Subgroup G, r = (Monoid.averageOrder G : ℝ) / (Monoid.averageOrder H : ℝ) }

/-- Unfolding lemma for `avgOrderRatioSet`. -/
theorem avgOrderRatioSet_def (C : FiniteGroupPred.{u}) :
    avgOrderRatioSet C =
      { r : ℝ | ∃ (G : Type u) (_ : Group G) (_ : Finite G),
        C G ∧ ∃ H : Subgroup G, r = (Monoid.averageOrder G : ℝ) / (Monoid.averageOrder H : ℝ) } :=
  by rfl

/-- Membership characterization for `avgOrderRatioSet`. -/
@[simp]
theorem mem_avgOrderRatioSet_iff (C : FiniteGroupPred.{u}) (r : ℝ) :
    r ∈ avgOrderRatioSet C ↔
      ∃ (G : Type u) (_ : Group G) (_ : Finite G),
        C G ∧ ∃ H : Subgroup G, r = (Monoid.averageOrder G : ℝ) / (Monoid.averageOrder H : ℝ) :=
  by rfl

/-- Monotonicity of $O_{\mathcal{C}}$ with respect to inclusion of group classes. -/
theorem avgOrderRatioSet_mono {C₁ C₂ : FiniteGroupPred.{u}}
    (hsub : ∀ (G : Type u) [Group G] [Finite G], C₁ G → C₂ G) :
    avgOrderRatioSet C₁ ⊆ avgOrderRatioSet C₂ := by
  rintro r ⟨G, _, _, hC, H, rfl⟩
  exact ⟨G, inferInstance, inferInstance, hsub G hC, H, rfl⟩

/-- Every element of $O_{\mathcal{C}}$ is strictly positive. -/
theorem avgOrderRatioSet_subset_Ioi (C : FiniteGroupPred.{u}) :
    avgOrderRatioSet C ⊆ Set.Ioi (0 : ℝ) := by
  rintro r ⟨G, _, _, _, H, rfl⟩
  have hG : (0 : ℝ) < (Monoid.averageOrder G : ℝ) :=
    Rat.cast_pos.mpr (Monoid.averageOrder_pos G)
  have hH : (0 : ℝ) < (Monoid.averageOrder H : ℝ) :=
    Rat.cast_pos.mpr (Monoid.averageOrder_pos H)
  exact div_pos hG hH

/-- Every element of $O_{\mathcal{C}}$ lies in $[0, \infty)$. -/
theorem avgOrderRatioSet_subset_Ici (C : FiniteGroupPred.{u}) :
    avgOrderRatioSet C ⊆ Set.Ici (0 : ℝ) :=
  (avgOrderRatioSet_subset_Ioi C).trans Set.Ioi_subset_Ici_self

/-- The closure of $O_{\mathcal{C}}$ in $\mathbb{R}$ is always contained in $[0, \infty)$. -/
theorem closure_avgOrderRatioSet_subset_Ici (C : FiniteGroupPred.{u}) :
    closure (avgOrderRatioSet C) ⊆ Set.Ici (0 : ℝ) :=
  closure_minimal (avgOrderRatioSet_subset_Ici C) isClosed_Ici

/-- For the class $\mathcal{A}$ of finite abelian groups,
$O_{\mathcal{A}} \subseteq [1, \infty)$. -/
theorem avgOrderRatioSet_abelian_subset_Ici_one :
    avgOrderRatioSet.{u} FiniteAbelianClass ⊆ Set.Ici (1 : ℝ) := by
  rintro r ⟨G, _, _, hG, H, rfl⟩
  have hle : (Monoid.averageOrder H : ℝ) ≤ (Monoid.averageOrder G : ℝ) :=
    Rat.cast_le.mpr (Group.averageOrder_subgroup_le_of_comm hG.is_comm.comm H)
  have hH : (0 : ℝ) < (Monoid.averageOrder H : ℝ) :=
    Rat.cast_pos.mpr (Monoid.averageOrder_pos H)
  exact (one_le_div hH).mpr hle

/-- The closure of $O_{\mathcal{A}}$ is contained in $[1, \infty)$. -/
theorem closure_avgOrderRatioSet_abelian_subset_Ici_one :
    closure (avgOrderRatioSet.{u} FiniteAbelianClass) ⊆ Set.Ici (1 : ℝ) :=
  closure_minimal avgOrderRatioSet_abelian_subset_Ici_one isClosed_Ici

/-- Equivalence between closure equality $\overline{A} = S$ in $\mathbb{R}$ and subspace density
of $A$ in $S$ when $A \subseteq S$ and $S$ is closed. -/
theorem closure_eq_iff_dense_subtype {A S : Set ℝ} (hAS : A ⊆ S) (hS : IsClosed S) :
    closure A = S ↔ Dense ((↑) ⁻¹' A : Set S) := by
  rw [dense_iff_closure_eq]
  constructor
  · intro hcl
    ext ⟨x, hx⟩
    simp only [Set.mem_univ, iff_true]
    have hx_cl : x ∈ closure A := hcl.symm ▸ hx
    rw [Metric.mem_closure_iff] at hx_cl ⊢
    intro ε hε
    obtain ⟨y, hy, hdist⟩ := hx_cl ε hε
    exact ⟨⟨y, hAS hy⟩, hy, hdist⟩
  · intro hdense
    refine Set.Subset.antisymm (closure_minimal hAS hS) ?_
    intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hx_sub : (⟨x, hx⟩ : S) ∈ closure ((↑) ⁻¹' A : Set S) := by
      rw [hdense]; exact Set.mem_univ _
    rw [Metric.mem_closure_iff] at hx_sub
    obtain ⟨⟨y, _⟩, hy, hdist⟩ := hx_sub ε hε
    exact ⟨y, hy, hdist⟩

/-- Isomorphism transfer for membership in `avgOrderRatioSet`: any ratio $o(G_0) / o(H_0)$ of a
`Type v` group $G_0$ and subgroup $H_0 \le G_0$ belongs to `avgOrderRatioSet.{u} C` whenever
there is an isomorphic `Type u` group $G_1$ satisfying `C G_1`. -/
theorem mem_avgOrderRatioSet_of_equiv {C : FiniteGroupPred.{u}}
    {G₀ : Type v} [Group G₀] (H₀ : Subgroup G₀)
    {G₁ : Type u} [Group G₁] [Finite G₁] (e : G₀ ≃* G₁) (hC : C G₁) :
    (Monoid.averageOrder G₀ : ℝ) / (Monoid.averageOrder H₀ : ℝ) ∈ avgOrderRatioSet C := by
  refine ⟨G₁, inferInstance, inferInstance, hC, H₀.map e.toMonoidHom, ?_⟩
  have heG : Monoid.averageOrder G₀ = Monoid.averageOrder G₁ := Monoid.averageOrder_congr e
  have heH : Monoid.averageOrder H₀ = Monoid.averageOrder (H₀.map e.toMonoidHom) :=
    Monoid.averageOrder_congr (e.subgroupMap H₀)
  rw [heG, heH]

/-- Universe lifting of a `Type` finite nilpotent group ratio into `avgOrderRatioSet.{u}`. -/
theorem mem_avgOrderRatioSet_nilpotent_of_type
    {G₀ : Type} [Group G₀] [Finite G₀] [Group.IsNilpotent G₀] (H₀ : Subgroup G₀) :
    (Monoid.averageOrder G₀ : ℝ) / (Monoid.averageOrder H₀ : ℝ) ∈
      avgOrderRatioSet.{u} FiniteNilpotentClass := by
  have hnil : Group.IsNilpotent (ULift.{u} G₀) :=
    (Group.isNilpotent_congr (MulEquiv.ulift : ULift.{u} G₀ ≃* G₀)).mpr inferInstance
  exact mem_avgOrderRatioSet_of_equiv H₀ MulEquiv.ulift.symm hnil

/-- Universe lifting of a `Type` finite abelian group ratio into `avgOrderRatioSet.{u}`. -/
theorem mem_avgOrderRatioSet_abelian_of_type
    {G₀ : Type} [Group G₀] [Finite G₀] (hcomm : IsMulCommutative G₀) (H₀ : Subgroup G₀) :
    (Monoid.averageOrder G₀ : ℝ) / (Monoid.averageOrder H₀ : ℝ) ∈
      avgOrderRatioSet.{u} FiniteAbelianClass := by
  have hab : IsMulCommutative (ULift.{u} G₀) :=
    ⟨⟨fun x y ↦ MulEquiv.ulift.injective (by simp [hcomm.is_comm.comm])⟩⟩
  exact mem_avgOrderRatioSet_of_equiv H₀ MulEquiv.ulift.symm hab

/-- The reciprocal average-order ratio set
$\{ o(H) / o(G) \mid G \in \mathcal{C},\; H \le G \} \subseteq \mathbb{R}$. -/
def invAvgOrderRatioSet (C : FiniteGroupPred.{u}) : Set ℝ :=
  { r : ℝ | ∃ (G : Type u) (_ : Group G) (_ : Finite G),
    C G ∧ ∃ H : Subgroup G, r = (Monoid.averageOrder H : ℝ) / (Monoid.averageOrder G : ℝ) }

/-- Unfolding lemma for `invAvgOrderRatioSet`. -/
theorem invAvgOrderRatioSet_def (C : FiniteGroupPred.{u}) :
    invAvgOrderRatioSet C =
      { r : ℝ | ∃ (G : Type u) (_ : Group G) (_ : Finite G),
        C G ∧ ∃ H : Subgroup G, r = (Monoid.averageOrder H : ℝ) / (Monoid.averageOrder G : ℝ) } :=
  by rfl

/-- `invAvgOrderRatioSet C` is the image of `avgOrderRatioSet C` under $x \mapsto x^{-1}$. -/
theorem invAvgOrderRatioSet_eq_image_inv (C : FiniteGroupPred.{u}) :
    invAvgOrderRatioSet C = (fun x : ℝ ↦ x⁻¹) '' avgOrderRatioSet C := by
  ext r
  simp only [invAvgOrderRatioSet_def, avgOrderRatioSet_def, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨G, instG, instF, hC, H, rfl⟩
    refine ⟨(Monoid.averageOrder G : ℝ) / (Monoid.averageOrder H : ℝ),
      ⟨G, instG, instF, hC, H, rfl⟩, ?_⟩
    rw [inv_div]
  · rintro ⟨x, ⟨G, instG, instF, hC, H, rfl⟩, rfl⟩
    refine ⟨G, instG, instF, hC, H, ?_⟩
    rw [inv_div]

/-- For finite abelian groups $\mathcal{A}$, `invAvgOrderRatioSet FiniteAbelianClass ⊆ [0, 1]`. -/
theorem invAvgOrderRatioSet_abelian_subset_Icc :
    invAvgOrderRatioSet.{u} FiniteAbelianClass ⊆ Set.Icc (0 : ℝ) 1 := by
  rw [invAvgOrderRatioSet_eq_image_inv]
  rintro _ ⟨x, hx, rfl⟩
  have hx1 : 1 ≤ x := avgOrderRatioSet_abelian_subset_Ici_one hx
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  exact ⟨(inv_pos.mpr hx0).le, inv_le_one_of_one_le₀ hx1⟩

end ClassesAndRatioSets

/-! ### 1-Indexed Primes and Elementary Abelian Prime Products -/

section PrimeProducts

/-- The 1-indexed $n$-th prime number $p_n$ (with $p_1 = 2$, $p_2 = 3$, $p_3 = 5$, $p_4 = 7$),
defined as `Nat.nth Nat.Prime (n - 1)`. -/
noncomputable def nthPrime (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n - 1)

/-- Definitional formula for `nthPrime`. -/
theorem nthPrime_def (n : ℕ) : nthPrime n = Nat.nth Nat.Prime (n - 1) := by rfl

/-- `nthPrime n` is prime for every $n$ (in particular for $n \ge 1$). -/
theorem nthPrime_prime (n : ℕ) : (nthPrime n).Prime :=
  Nat.prime_nth_prime (n - 1)

/-- Strict monotonicity of `nthPrime` on positive naturals. -/
theorem nthPrime_strictMono {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    nthPrime m < nthPrime n :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)

/-- Injectivity of `nthPrime` on positive naturals. -/
theorem nthPrime_inj {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (heq : nthPrime m = nthPrime n) :
    m = n := by
  rcases lt_trichotomy m n with h | rfl | h
  · exact (ne_of_lt (nthPrime_strictMono hm h) heq).elim
  · rfl
  · exact (ne_of_gt (nthPrime_strictMono hn h) heq).elim

/-- Lower bound $n + 1 \le p_n$ for every $n \ge 1$. -/
theorem add_one_le_nthPrime {n : ℕ} (hn : 1 ≤ n) : n + 1 ≤ nthPrime n := by
  have h := Nat.add_two_le_nth_prime (n - 1)
  rw [nthPrime_def]
  omega

/-- The 4-th prime is $p_4 = 7$. -/
theorem nthPrime_four : nthPrime 4 = 7 := by
  simp [nthPrime_def]

/-- For every $n \ge 4$, $7 \le p_n$. -/
theorem seven_le_nthPrime {n : ℕ} (hn : 4 ≤ n) : 7 ≤ nthPrime n := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · exact nthPrime_four.ge
  · exact (nthPrime_four ▸ nthPrime_strictMono (by omega) hgt).le

/-- Elementary abelian prime-product group $\prod_{n \in I} C_{p_n}^m$. -/
abbrev ElemAbelianPrimePow (m : ℕ) (I : Finset ℕ) : Type :=
  (n : I) → Fin m → Multiplicative (ZMod (nthPrime n.1))

/-- Average-order ratio
$o\bigl(\prod_{n \in I} C_{p_n}^m\bigr) / o\bigl(\prod_{n \in I} C_{p_n}^{m - 1}\bigr)$. -/
noncomputable def elemAbelianPrimeProdRatio (m : ℕ) (I : Finset ℕ) : ℝ :=
  (Monoid.averageOrder (ElemAbelianPrimePow m I) : ℝ) /
    (Monoid.averageOrder (ElemAbelianPrimePow (m - 1) I) : ℝ)

/-- Definitional formula for `elemAbelianPrimeProdRatio`. -/
theorem elemAbelianPrimeProdRatio_def (m : ℕ) (I : Finset ℕ) :
    elemAbelianPrimeProdRatio m I =
      (Monoid.averageOrder (ElemAbelianPrimePow m I) : ℝ) /
        (Monoid.averageOrder (ElemAbelianPrimePow (m - 1) I) : ℝ) := by rfl

/-- Set of ratios
$\{ o(\prod_{n \in I} C_{p_n}^m) / o(\prod_{n \in I} C_{p_n}^{m-1}) \mid
I \subset \mathbb{N}^* \setminus J,\; |I| < \infty \}$. -/
def elemAbelianRatioSet (m : ℕ) (J : Finset ℕ) : Set ℝ :=
  { r : ℝ | ∃ I : Finset ℕ, (∀ n ∈ I, 1 ≤ n ∧ n ∉ J) ∧ r = elemAbelianPrimeProdRatio m I }

/-- Definitional formula for `elemAbelianRatioSet`. -/
theorem elemAbelianRatioSet_def (m : ℕ) (J : Finset ℕ) :
    elemAbelianRatioSet m J =
      { r : ℝ | ∃ I : Finset ℕ, (∀ n ∈ I, 1 ≤ n ∧ n ∉ J) ∧ r = elemAbelianPrimeProdRatio m I } :=
  by rfl

/-- Multiplicative factorization of `Monoid.averageOrder (ElemAbelianPrimePow m I)` over $n \in I$
when all indices $n \in I$ are positive. -/
theorem averageOrder_elemAbelianPrimePow (m : ℕ) {I : Finset ℕ} (hI : ∀ n ∈ I, 1 ≤ n) :
    Monoid.averageOrder (ElemAbelianPrimePow m I) =
      ∏ n ∈ I, Monoid.averageOrder (Fin m → Multiplicative (ZMod (nthPrime n))) := by
  have hnz : ∀ n : ℕ, NeZero (nthPrime n) := fun n ↦ ⟨(nthPrime_prime n).ne_zero⟩
  have hfin : ∀ i : I, Finite (Fin m → Multiplicative (ZMod (nthPrime i.1))) := fun i ↦ by
    have := hnz i.1
    infer_instance
  have hcard : ∀ n : ℕ,
      Nat.card (Fin m → Multiplicative (ZMod (nthPrime n))) = (nthPrime n) ^ m := fun n ↦ by
    have := hnz n
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_multiplicative,
      ZMod.card (nthPrime n), Fintype.card_fin]
  have hcop : Pairwise fun i j : I ↦
      (Nat.card (Fin m → Multiplicative (ZMod (nthPrime i.1)))).Coprime
        (Nat.card (Fin m → Multiplicative (ZMod (nthPrime j.1)))) := fun i j hij ↦ by
    dsimp only
    rw [hcard i.1, hcard j.1]
    have hne : nthPrime i.1 ≠ nthPrime j.1 := fun heq ↦
      hij (Subtype.ext (nthPrime_inj (hI i.1 i.2) (hI j.1 j.2) heq))
    exact ((Nat.coprime_primes (nthPrime_prime i.1) (nthPrime_prime j.1)).mpr hne).pow m m
  rw [Monoid.averageOrder_pi_of_pairwise_coprime hcop]
  exact Finset.prod_coe_sort I fun n ↦
    Monoid.averageOrder (Fin m → Multiplicative (ZMod (nthPrime n)))

/-- Product factorization of `elemAbelianPrimeProdRatio m I` for $I \subset \mathbb{N}^*$. -/
theorem elemAbelianPrimeProdRatio_eq_prod (m : ℕ) {I : Finset ℕ} (hI : ∀ n ∈ I, 1 ≤ n) :
    elemAbelianPrimeProdRatio m I =
      ∏ n ∈ I,
        ((Monoid.averageOrder (Fin m → Multiplicative (ZMod (nthPrime n))) : ℝ) /
          (Monoid.averageOrder (Fin (m - 1) → Multiplicative (ZMod (nthPrime n))) : ℝ)) := by
  rw [elemAbelianPrimeProdRatio_def, averageOrder_elemAbelianPrimePow m hI,
    averageOrder_elemAbelianPrimePow (m - 1) hI]
  push_cast
  rw [Finset.prod_div_distrib]

/-- Subgroup realization: for $m \ge 1$ and $I \subset \mathbb{N}^*$, the ratio
`elemAbelianPrimeProdRatio m I` belongs to `avgOrderRatioSet.{u} FiniteAbelianClass`. -/
theorem elemAbelianPrimeProdRatio_mem_avgOrderRatioSet {m : ℕ} (hm : 1 ≤ m) {I : Finset ℕ} :
    elemAbelianPrimeProdRatio m I ∈ avgOrderRatioSet.{u} FiniteAbelianClass := by
  have hnz : ∀ n : ℕ, NeZero (nthPrime n) := fun n ↦ ⟨(nthPrime_prime n).ne_zero⟩
  have hfin : Finite (ElemAbelianPrimePow m I) := by
    have : ∀ n : I, Finite (Fin m → Multiplicative (ZMod (nthPrime n.1))) := fun n ↦ by
      have := hnz n.1
      infer_instance
    infer_instance
  let H : Subgroup (ElemAbelianPrimePow m I) :=
    { carrier := { f | ∀ n : I, f n ⟨m - 1, by omega⟩ = 1 }
      mul_mem' := fun ha hb n ↦ by simp [ha n, hb n]
      one_mem' := fun n ↦ rfl
      inv_mem' := fun ha n ↦ by simp [ha n] }
  let e : ElemAbelianPrimePow (m - 1) I ≃* H :=
    { toFun := fun g ↦
        ⟨fun n k ↦ if hk : (k : ℕ) < m - 1 then g n ⟨k, hk⟩ else 1,
          fun n ↦ by simp⟩
      invFun := fun f n k ↦ f.1 n ⟨k.1, by omega⟩
      left_inv := fun g ↦ by
        ext n k
        simp [k.isLt]
      right_inv := fun f ↦ by
        ext n k
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ (by omega : (k : ℕ) < (m - 1) + 1)) with hk | hk
        · simp [hk]
        · have hk_eq : k = ⟨m - 1, by omega⟩ := Fin.ext hk
          rw [hk_eq]
          simp [(f.2 n).symm]
      map_mul' := fun g₁ g₂ ↦ by
        ext n k
        by_cases hk : (k : ℕ) < m - 1 <;> simp [hk] }
  have havg : Monoid.averageOrder (ElemAbelianPrimePow (m - 1) I) = Monoid.averageOrder H :=
    Monoid.averageOrder_congr e
  have hcomm : IsMulCommutative (ElemAbelianPrimePow m I) :=
    ⟨⟨fun x y ↦ by ext n k; simp [mul_comm]⟩⟩
  rw [elemAbelianPrimeProdRatio_def, havg]
  exact mem_avgOrderRatioSet_abelian_of_type hcomm H

end PrimeProducts

end Papers.arxiv_2303_04886
