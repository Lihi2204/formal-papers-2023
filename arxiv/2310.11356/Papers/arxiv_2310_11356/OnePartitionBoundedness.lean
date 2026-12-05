module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Karam, "The interplay between
   bounded ranks of tensors arising from partitions", arXiv:2310.11356,
   https://arxiv.org/abs/2310.11356v1, DOI: https://doi.org/10.1112/mtk.12277. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_11356.Defs
public import Papers.arxiv_2310_11356.DualAndNaslund
public import Papers.arxiv_2310_11356.RankBasics
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Boundedness for Single-Partition Ranks and Flattening-Rank Tensor Rank Bound

This module formalizes two results from Thomas Karam's *The interplay between bounded ranks of
tensors arising from partitions* (`arXiv:2310.11356`), under standard Lean axioms:

1. **Proposition 4.1 (`hasRRankLe_singleton_inf_of_minimal`, `one_partition_boundedness_le`,
   `one_partition_boundedness`)**: If a tensor `T` has `{P}`-rank `r` and `{Q}`-rank `s'`, then
   its `({P} ∧ {Q})`-rank is at most `(r * s') ^ P.parts.card ≤ (r * s') ^ s.card`.
2. **Example 2.2 (`example2_flattening_ranks_bound_tensorRank`)**: If an order-`d` tensor `T`
   (`d ≥ 3`) has `j`-flattening rank at most `k j` for all `0 ≤ j < d - 1`, then its tensor rank
   is at most `∏ j : Fin (d - 1), k j`.
-/

namespace Papers.arxiv_2310_11356

public section

section OnePartitionBoundedness

variable {ι : Type*} [DecidableEq ι] {X : ι → Type*} {F : Type*}

/-- Every tensor `T` with `HasRRankLe {P} r T` decomposes into `r` products over `P.parts`. -/
private theorem exists_part_decomp_of_hasRRankLe_singleton [CommSemiring F] {s : Finset ι}
    {P : Finpartition s} {r : ℕ} {T : Tensor X F s} (hT : HasRRankLe {P} r T) :
    ∃ a : Fin r → ∀ J : P.parts, Tensor X F J.1,
      ∀ x, T x = ∑ i : Fin r, ∏ J : P.parts, a i J (restrict (P.subset J.2) x) := by
  rw [hasRRankLe_def] at hT
  rcases hT with ⟨f, hf, rfl⟩
  have hex : ∀ i : Fin r, ∃ a : ∀ J : P.parts, Tensor X F J.1,
      ∀ x, f i x = ∏ J : P.parts, a J (restrict (P.subset J.2) x) := by
    intro i
    rcases (hasRRankOne_def {P} (f i)).mp (hf i) with ⟨Q, hQ, hQf⟩
    rw [Finset.mem_singleton] at hQ
    rw [hQ] at hQf
    exact (hasPartRankOne_def P (f i)).mp hQf
  choose a ha using hex
  refine ⟨a, fun x => ?_⟩
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => ha i x

/-- Product of all factors of `a` except the part `J₁`, viewed as a tensor on `s \ J₁`. -/
private def avoidProd [CommMonoid F] {s : Finset ι} {P : Finpartition s}
    (a : ∀ J : P.parts, Tensor X F J.1) (J₁ : P.parts) : Tensor X F (s \ J₁.1) :=
  fun y =>
    ∏ K : (P.avoid J₁.1).parts,
      a ⟨K.1, (Finset.mem_erase.mp (by rw [← parts_avoid_of_mem J₁.2]; exact K.2)).2⟩
        (restrict ((P.avoid J₁.1).subset K.2) y)

/-- Splitting a product over `P.parts` into `avoidProd a J₁` on `s \ J₁` and `a J₁` on `J₁`. -/
private theorem prod_parts_eq_mulSplit_avoidProd [CommMonoid F] {s : Finset ι}
    {P : Finpartition s} (a : ∀ J : P.parts, Tensor X F J.1) (J₁ : P.parts) (x : ∀ k : s, X k) :
    (∏ J : P.parts, a J (restrict (P.subset J.2) x)) =
      mulSplit (P.subset J₁.2) (avoidProd a J₁) (a J₁) x := by
  rw [mulSplit_apply, avoidProd]
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ J₁)]
  congr 1
  have hav : (P.avoid J₁.1).parts = P.parts.erase J₁.1 := parts_avoid_of_mem J₁.2
  refine Finset.prod_bij
    (fun (K : P.parts) (hK : K ∈ Finset.univ.erase J₁) =>
      (⟨K.1, hav ▸ Finset.mem_erase.mpr
        ⟨fun h => (Finset.mem_erase.mp hK).1 (Subtype.ext h), K.2⟩⟩ : (P.avoid J₁.1).parts))
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : (P.avoid J₁.1).parts → Finset ι) h))
    ?_ ?_
  · intro K _
    have hK' : K.1 ∈ P.parts.erase J₁.1 := by rw [← hav]; exact K.2
    refine ⟨⟨K.1, (Finset.mem_erase.mp hK').2⟩, ?_, Subtype.ext rfl⟩
    exact Finset.mem_erase.mpr
      ⟨fun h => (Finset.mem_erase.mp hK').1 (congrArg Subtype.val h), Finset.mem_univ _⟩
  · intro K _
    simp only [restrict_restrict]

/-- Replacing the `J₁`-factor in a `P`-product yields a tensor of `{P}`-rank at most `1`. -/
private theorem hasPartRankOne_mulSplit_avoidProd [CommMonoid F] {s : Finset ι}
    {P : Finpartition s} (a : ∀ J : P.parts, Tensor X F J.1) (J₁ : P.parts)
    (B : Tensor X F J₁.1) :
    HasPartRankOne P (mulSplit (P.subset J₁.2) (avoidProd a J₁) B) := by
  rw [hasPartRankOne_def]
  let a' : ∀ J : P.parts, Tensor X F J.1 := fun J z =>
    if h : J = J₁ then B (fun k => z ⟨k.1, by rw [h]; exact k.2⟩) else a J z
  refine ⟨a', fun x => ?_⟩
  rw [prod_parts_eq_mulSplit_avoidProd a' J₁ x, mulSplit_apply, mulSplit_apply]
  congr 1
  · unfold avoidProd
    refine Finset.prod_congr rfl fun K _ => ?_
    have hKe : K.1 ∈ P.parts.erase J₁.1 := by rw [← parts_avoid_of_mem J₁.2]; exact K.2
    have hne : (⟨K.1, (Finset.mem_erase.mp hKe).2⟩ : P.parts) ≠ J₁ :=
      fun heq => (Finset.mem_erase.mp hKe).1 (congrArg Subtype.val heq)
    simp [a', hne]
  · simp only [a', ↓reduceDIte]

/-- In a minimal `{P}`-rank decomposition of `T`, for every part `J₁ ∈ P` the complementary
products `A_{i, J₁}` are linearly independent. -/
private theorem linearIndependent_avoidProd_of_minimal [Field F] {s : Finset ι}
    {P : Finpartition s} {r₀ : ℕ} {T : Tensor X F s} (hmin : rRank {P} T = r₀)
    (a : Fin r₀ → ∀ J : P.parts, Tensor X F J.1)
    (hT : ∀ x, T x = ∑ i : Fin r₀, ∏ J : P.parts, a i J (restrict (P.subset J.2) x))
    (J₁ : P.parts) :
    LinearIndependent F (fun i : Fin r₀ => avoidProd (a i) J₁) := by
  cases r₀ with
  | zero => exact linearIndependent_empty_type
  | succ n =>
    by_contra hdep
    rw [Fintype.not_linearIndependent_iff] at hdep
    rcases hdep with ⟨c, hsum, i₀, hc₀⟩
    have hAi₀ : avoidProd (a i₀) J₁ =
        ∑ k : Fin n, (-(c i₀)⁻¹ * c (i₀.succAbove k)) • avoidProd (a (i₀.succAbove k)) J₁ := by
      have hsplit : c i₀ • avoidProd (a i₀) J₁ +
          ∑ k : Fin n, c (i₀.succAbove k) • avoidProd (a (i₀.succAbove k)) J₁ = 0 := by
        rwa [← Fin.sum_univ_succAbove (fun i => c i • avoidProd (a i) J₁) i₀]
      have h1 : c i₀ • avoidProd (a i₀) J₁ =
          -(∑ k : Fin n, c (i₀.succAbove k) • avoidProd (a (i₀.succAbove k)) J₁) :=
        eq_neg_of_add_eq_zero_left hsplit
      have h2 := congrArg ((c i₀)⁻¹ • ·) h1
      rw [smul_smul, inv_mul_cancel₀ hc₀, one_smul, smul_neg, ← neg_smul, Finset.smul_sum] at h2
      rw [h2]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_smul]
    let B' : Fin n → Tensor X F J₁.1 := fun k =>
      a (i₀.succAbove k) J₁ + (-(c i₀)⁻¹ * c (i₀.succAbove k)) • a i₀ J₁
    let f : Fin n → Tensor X F s := fun k =>
      mulSplit (P.subset J₁.2) (avoidProd (a (i₀.succAbove k)) J₁) (B' k)
    have hle : HasRRankLe {P} n T := by
      rw [hasRRankLe_def]
      refine ⟨f, fun k => (hasRRankOne_def {P} (f k)).mpr
        ⟨P, Finset.mem_singleton_self P,
          hasPartRankOne_mulSplit_avoidProd (a (i₀.succAbove k)) J₁ (B' k)⟩, ?_⟩
      funext x
      rw [hT x, Finset.sum_apply]
      have hT' : (∑ i : Fin (n + 1), ∏ J : P.parts, a i J (restrict (P.subset J.2) x)) =
          ∑ i : Fin (n + 1), mulSplit (P.subset J₁.2) (avoidProd (a i) J₁) (a i J₁) x :=
        Finset.sum_congr rfl fun i _ => prod_parts_eq_mulSplit_avoidProd (a i) J₁ x
      rw [hT', Fin.sum_univ_succAbove
        (fun i => mulSplit (P.subset J₁.2) (avoidProd (a i) J₁) (a i J₁) x) i₀]
      simp only [f, B', mulSplit_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hAi₀, Finset.sum_apply, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have hrle : rRank {P} T ≤ n := rRank_le_of_hasRRankLe hle
    omega

/-- Uniqueness of the pair `(J₁, J₂) ∈ P.parts × Q.parts` with nonempty intersection `K`. -/
private theorem inf_parts_unique {s : Finset ι} {P Q : Finpartition s}
    {J₁ J₁' : P.parts} {J₂ J₂' : Q.parts}
    (hne : J₁.1 ∩ J₂.1 ≠ ∅) (heq : J₁.1 ∩ J₂.1 = J₁'.1 ∩ J₂'.1) :
    J₁ = J₁' ∧ J₂ = J₂' := by
  rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨a, ha⟩
  have ha' : a ∈ J₁'.1 ∩ J₂'.1 := heq ▸ ha
  have h1 : J₁ = J₁' := by
    by_contra hdiff
    have hdisj := P.disjoint J₁.2 J₁'.2 (fun h => hdiff (Subtype.ext h))
    exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp ha').1
  have h2 : J₂ = J₂' := by
    by_contra hdiff
    have hdisj := Q.disjoint J₂.2 J₂'.2 (fun h => hdiff (Subtype.ext h))
    exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp ha).2 (Finset.mem_inter.mp ha').2
  exact ⟨h1, h2⟩

/-- Each fixed choice `(j_{J₁}, u_{J₁})_{J₁ ∈ P}` yields a `{P ⊓ Q}`-rank-at-most-`1` tensor. -/
private theorem hasPartRankOne_inf_of_glued_prod [CommMonoid F] {s : Finset ι}
    (hs : s.Nonempty) (P Q : Finpartition s) {s₀ : ℕ}
    (b : Fin s₀ → ∀ J₂ : Q.parts, Tensor X F J₂.1)
    (c : F)
    (j : P.parts → Fin s₀) (u : ∀ J₁ : P.parts, ∀ k : ↥(s \ J₁.1), X k) :
    HasPartRankOne (P ⊓ Q) (fun x =>
      c * ∏ J₁ : P.parts, ∏ J₂ : Q.parts,
        b (j J₁) J₂ (restrict (Q.subset J₂.2)
          (glue (P.subset J₁.2) (u J₁) (restrict (P.subset J₁.2) x)))) := by
  let S₀ : Finset (P.parts × Q.parts) :=
    Finset.univ.filter fun p => p.1.1 ∩ p.2.1 = ∅
  let S₁ : Finset (P.parts × Q.parts) :=
    Finset.univ.filter fun p => p.1.1 ∩ p.2.1 ≠ ∅
  let c₀ : F :=
    ∏ p : S₀,
      b (j p.1.1) p.1.2 (fun k =>
        u p.1.1 ⟨k.1, Finset.mem_sdiff.mpr ⟨Q.subset p.1.2.2 k.2, fun hk => by
          have hempty : p.1.1.1 ∩ p.1.2.1 = ∅ := (Finset.mem_filter.mp p.2).2
          have hmem : k.1 ∈ p.1.1.1 ∩ p.1.2.1 := Finset.mem_inter.mpr ⟨hk, k.2⟩
          rw [hempty] at hmem
          exact Finset.notMem_empty k.1 hmem⟩⟩)
  have hexK : ∀ K : (P ⊓ Q).parts,
      ∃ p : P.parts × Q.parts, p.1.1 ∩ p.2.1 = K.1 := by
    rintro ⟨K, hK⟩
    rw [Finpartition.parts_inf, Finset.mem_erase, Finset.mem_image] at hK
    rcases hK.2 with ⟨⟨A, B⟩, hAB, hABeq⟩
    rcases Finset.mem_product.mp hAB with ⟨hA, hB⟩
    exact ⟨(⟨A, hA⟩, ⟨B, hB⟩), hABeq⟩
  choose pK hpK using hexK
  let g : ∀ K : (P ⊓ Q).parts, Tensor X F K.1 := fun K z =>
    b (j (pK K).1) (pK K).2 (fun k =>
      if hk : k.1 ∈ (pK K).1.1 then
        z ⟨k.1, by rw [← hpK K]; exact Finset.mem_inter.mpr ⟨hk, k.2⟩⟩
      else
        u (pK K).1 ⟨k.1, Finset.mem_sdiff.mpr ⟨Q.subset (pK K).2.2 k.2, hk⟩⟩)
  have hcore : HasPartRankOne (P ⊓ Q) (fun x =>
      ∏ K : (P ⊓ Q).parts, g K (restrict ((P ⊓ Q).subset K.2) x)) :=
    (hasPartRankOne_def (P ⊓ Q) _).mpr ⟨g, fun _ => rfl⟩
  have hsmul := hasPartRankOne_smul hs (c * c₀) hcore
  convert hsmul using 1
  funext x
  change c * (∏ J₁ : P.parts, ∏ J₂ : Q.parts,
      b (j J₁) J₂ (restrict (Q.subset J₂.2)
        (glue (P.subset J₁.2) (u J₁) (restrict (P.subset J₁.2) x)))) =
    (c * c₀) * ∏ K : (P ⊓ Q).parts, g K (restrict ((P ⊓ Q).subset K.2) x)
  rw [mul_assoc]
  congr 1
  let Fprod : P.parts × Q.parts → F := fun p =>
    b (j p.1) p.2 (restrict (Q.subset p.2.2)
      (glue (P.subset p.1.2) (u p.1) (restrict (P.subset p.1.2) x)))
  have hpair : (∏ J₁ : P.parts, ∏ J₂ : Q.parts,
      b (j J₁) J₂ (restrict (Q.subset J₂.2)
        (glue (P.subset J₁.2) (u J₁) (restrict (P.subset J₁.2) x)))) =
      ∏ p : P.parts × Q.parts, Fprod p :=
    (Fintype.prod_prod_type Fprod).symm
  rw [hpair]
  rw [← Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (P.parts × Q.parts)))
    (p := fun p => p.1.1 ∩ p.2.1 = ∅)]
  congr 1
  · rw [← Finset.prod_coe_sort S₀]
    refine Finset.prod_congr rfl fun p _ => ?_
    dsimp only [Fprod]
    congr 1
    funext k
    have hk : k.1 ∉ p.1.1.1 := by
      intro hmem
      have hmem' : k.1 ∈ p.1.1.1 ∩ p.1.2.1 := Finset.mem_inter.mpr ⟨hmem, k.2⟩
      rw [(Finset.mem_filter.mp p.2).2] at hmem'
      exact Finset.notMem_empty k.1 hmem'
    simp [restrict_apply, glue_apply_notMem, hk]
  · refine Finset.prod_bij
      (fun p hp => (⟨p.1.1 ∩ p.2.1, by
        rw [Finpartition.parts_inf, Finset.mem_erase, Finset.mem_image]
        exact ⟨(Finset.mem_filter.mp hp).2, (p.1.1, p.2.1),
          Finset.mem_product.mpr ⟨p.1.2, p.2.2⟩, rfl⟩⟩ : (P ⊓ Q).parts))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ heq
      have hne₁ : p₁.1.1 ∩ p₁.2.1 ≠ ∅ := (Finset.mem_filter.mp hp₁).2
      have hval : p₁.1.1 ∩ p₁.2.1 = p₂.1.1 ∩ p₂.2.1 := congrArg Subtype.val heq
      rcases inf_parts_unique hne₁ hval with ⟨h1, h2⟩
      exact Prod.ext h1 h2
    · intro K _
      have hKne : K.1 ≠ ∅ := (P ⊓ Q).ne_bot K.2
      refine ⟨pK K, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpK K ▸ hKne⟩,
        Subtype.ext (hpK K)⟩
    · intro p hp
      have hne : p.1.1 ∩ p.2.1 ≠ ∅ := (Finset.mem_filter.mp hp).2
      change Fprod p = g (⟨p.1.1 ∩ p.2.1, _⟩ : (P ⊓ Q).parts) (restrict _ x)
      generalize hKeq : (⟨p.1.1 ∩ p.2.1, by
        rw [Finpartition.parts_inf, Finset.mem_erase, Finset.mem_image]
        exact ⟨hne, (p.1.1, p.2.1), Finset.mem_product.mpr ⟨p.1.2, p.2.2⟩, rfl⟩⟩ :
        (P ⊓ Q).parts) = K
      have hKval : p.1.1 ∩ p.2.1 = K.1 := congrArg Subtype.val hKeq
      have hpeq : p = pK K := by
        rcases inf_parts_unique hne (hKval.trans (hpK K).symm) with ⟨h1, h2⟩
        exact Prod.ext h1 h2
      subst hpeq
      dsimp only [Fprod, g]
      congr 1
      funext k
      by_cases hk : k.1 ∈ (pK K).1.1
      · simp [restrict_apply, glue_apply_mem, hk]
      · simp [restrict_apply, glue_apply_notMem, hk]

/-- Single-partition decomposition bound: `T` admits a `({P} ∧ {Q})`-rank decomposition of length
`(rRank {P} T * rRank {Q} T) ^ P.parts.card`. -/
theorem hasRRankLe_singleton_inf_of_minimal [Field F] [∀ j, Finite (X j)]
    {s : Finset ι} (hs : s.Nonempty) (P Q : Finpartition s) (T : Tensor X F s) :
    HasRRankLe (familyInf {P} {Q}) ((rRank {P} T * rRank {Q} T) ^ P.parts.card) T := by
  have : ∀ j, Fintype (X j) := fun j => Fintype.ofFinite (X j)
  set r₀ : ℕ := rRank {P} T with hr₀_def
  set s₀ : ℕ := rRank {Q} T with hs₀_def
  rcases exists_part_decomp_of_hasRRankLe_singleton
      (hasRRankLe_rRank hs (Finset.singleton_nonempty P) T) with ⟨a, ha⟩
  rcases exists_part_decomp_of_hasRRankLe_singleton
      (hasRRankLe_rRank hs (Finset.singleton_nonempty Q) T) with ⟨b, hb⟩
  have hli : ∀ J₁ : P.parts, LinearIndependent F (fun i : Fin r₀ => avoidProd (a i) J₁) :=
    fun J₁ => linearIndependent_avoidProd_of_minimal hr₀_def.symm a ha J₁
  have hdual : ∀ J₁ : P.parts,
      ∃ (U : Finset (∀ k : ↥(s \ J₁.1), X k)) (Astar : Fin r₀ → Tensor X F (s \ J₁.1)),
        U.card = r₀ ∧
        (∀ i y, y ∉ U → Astar i y = 0) ∧
        (∀ i i', ∑ y : ∀ k : ↥(s \ J₁.1), X k,
          Astar i y * avoidProd (a i') J₁ y = if i = i' then 1 else 0) :=
    fun J₁ => exists_dual_family_supported (fun i => avoidProd (a i) J₁) (hli J₁)
  choose U Astar hUcard hUsupp hUdual using hdual
  let eU : ∀ J₁ : P.parts, Fin r₀ ≃ ↥(U J₁) :=
    fun J₁ => ((U J₁).equivFinOfCardEq (hUcard J₁)).symm
  let uVal : ∀ J₁ : P.parts, Fin r₀ → (∀ k : ↥(s \ J₁.1), X k) :=
    fun J₁ m => (eU J₁ m).1
  have ha_eq : ∀ (J₁ : P.parts) (i : Fin r₀) (z : ∀ k : J₁.1, X k),
      a i J₁ z =
        ∑ p : Fin s₀ × Fin r₀,
          Astar J₁ i (uVal J₁ p.2) *
            ∏ J₂ : Q.parts,
              b p.1 J₂ (restrict (Q.subset J₂.2) (glue (P.subset J₁.2) (uVal J₁ p.2) z)) := by
    intro J₁ i z
    have hL : ∑ y : ∀ k : ↥(s \ J₁.1), X k, Astar J₁ i y * T (glue (P.subset J₁.2) y z) =
        a i J₁ z := by
      calc
        ∑ y : ∀ k : ↥(s \ J₁.1), X k, Astar J₁ i y * T (glue (P.subset J₁.2) y z)
            = ∑ y : ∀ k : ↥(s \ J₁.1), X k,
                ∑ i' : Fin r₀,
                  (Astar J₁ i y * avoidProd (a i') J₁ y) * a i' J₁ z := by
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [ha, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i' _ => ?_
              rw [prod_parts_eq_mulSplit_avoidProd (a i') J₁, mulSplit_glue, mul_assoc]
        _ = ∑ i' : Fin r₀,
              (∑ y : ∀ k : ↥(s \ J₁.1), X k, Astar J₁ i y * avoidProd (a i') J₁ y) *
                a i' J₁ z := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun i' _ => (Finset.sum_mul _ _ _).symm
        _ = ∑ i' : Fin r₀, (if i = i' then 1 else 0) * a i' J₁ z := by
              refine Finset.sum_congr rfl fun i' _ => by rw [hUdual J₁ i i']
        _ = a i J₁ z := by simp
    have hR : ∑ y : ∀ k : ↥(s \ J₁.1), X k, Astar J₁ i y * T (glue (P.subset J₁.2) y z) =
        ∑ p : Fin s₀ × Fin r₀,
          Astar J₁ i (uVal J₁ p.2) *
            ∏ J₂ : Q.parts,
              b p.1 J₂ (restrict (Q.subset J₂.2) (glue (P.subset J₁.2) (uVal J₁ p.2) z)) := by
      calc
        ∑ y : ∀ k : ↥(s \ J₁.1), X k, Astar J₁ i y * T (glue (P.subset J₁.2) y z)
            = ∑ y ∈ U J₁, Astar J₁ i y * T (glue (P.subset J₁.2) y z) := by
              refine (Finset.sum_subset (Finset.subset_univ (U J₁)) ?_).symm
              intro y _ hy
              rw [hUsupp J₁ i y hy, zero_mul]
        _ = ∑ u : ↥(U J₁), Astar J₁ i u.1 * T (glue (P.subset J₁.2) u.1 z) :=
              (Finset.sum_coe_sort (U J₁) _).symm
        _ = ∑ m : Fin r₀, Astar J₁ i (uVal J₁ m) * T (glue (P.subset J₁.2) (uVal J₁ m) z) :=
              (Equiv.sum_comp (eU J₁)
                (fun u : ↥(U J₁) => Astar J₁ i u.1 * T (glue (P.subset J₁.2) u.1 z))).symm
        _ = ∑ m : Fin r₀, ∑ j : Fin s₀,
              Astar J₁ i (uVal J₁ m) *
                ∏ J₂ : Q.parts,
                  b j J₂ (restrict (Q.subset J₂.2) (glue (P.subset J₁.2) (uVal J₁ m) z)) := by
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [hb, Finset.mul_sum]
        _ = ∑ j : Fin s₀, ∑ m : Fin r₀,
              Astar J₁ i (uVal J₁ m) *
                ∏ J₂ : Q.parts,
                  b j J₂ (restrict (Q.subset J₂.2) (glue (P.subset J₁.2) (uVal J₁ m) z)) :=
              Finset.sum_comm
        _ = _ := (Fintype.sum_prod_type (fun p : Fin s₀ × Fin r₀ =>
              Astar J₁ i (uVal J₁ p.2) *
                ∏ J₂ : Q.parts,
                  b p.1 J₂ (restrict (Q.subset J₂.2) (glue (P.subset J₁.2) (uVal J₁ p.2) z)))).symm
    exact hL.symm.trans hR
  let κ := P.parts → Fin s₀ × Fin r₀
  let coeff : κ → F := fun φ => ∑ i : Fin r₀, ∏ J₁ : P.parts, Astar J₁ i (uVal J₁ (φ J₁).2)
  let G : κ → Tensor X F s := fun φ x =>
    coeff φ * ∏ J₁ : P.parts, ∏ J₂ : Q.parts,
      b (φ J₁).1 J₂ (restrict (Q.subset J₂.2)
        (glue (P.subset J₁.2) (uVal J₁ (φ J₁).2) (restrict (P.subset J₁.2) x)))
  have hT_eq : T = ∑ φ : κ, G φ := by
    funext x
    rw [ha x, Finset.sum_apply]
    calc
      ∑ i : Fin r₀, ∏ J₁ : P.parts, a i J₁ (restrict (P.subset J₁.2) x)
          = ∑ i : Fin r₀, ∏ J₁ : P.parts, ∑ p : Fin s₀ × Fin r₀,
              Astar J₁ i (uVal J₁ p.2) *
                ∏ J₂ : Q.parts, b p.1 J₂ (restrict (Q.subset J₂.2)
                  (glue (P.subset J₁.2) (uVal J₁ p.2) (restrict (P.subset J₁.2) x))) := by
            refine Finset.sum_congr rfl fun i _ =>
              Finset.prod_congr rfl fun J₁ _ => ha_eq J₁ i (restrict (P.subset J₁.2) x)
      _ = ∑ i : Fin r₀, ∑ φ : κ,
            (∏ J₁ : P.parts, Astar J₁ i (uVal J₁ (φ J₁).2)) *
              (∏ J₁ : P.parts, ∏ J₂ : Q.parts,
                b (φ J₁).1 J₂ (restrict (Q.subset J₂.2)
                  (glue (P.subset J₁.2) (uVal J₁ (φ J₁).2) (restrict (P.subset J₁.2) x)))) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Fintype.prod_sum]
            exact Finset.sum_congr rfl fun φ _ => Finset.prod_mul_distrib
      _ = ∑ φ : κ, ∑ i : Fin r₀,
            (∏ J₁ : P.parts, Astar J₁ i (uVal J₁ (φ J₁).2)) *
              (∏ J₁ : P.parts, ∏ J₂ : Q.parts,
                b (φ J₁).1 J₂ (restrict (Q.subset J₂.2)
                  (glue (P.subset J₁.2) (uVal J₁ (φ J₁).2) (restrict (P.subset J₁.2) x)))) :=
            Finset.sum_comm
      _ = ∑ φ : κ, G φ x := by
            refine Finset.sum_congr rfl fun φ _ => (Finset.sum_mul _ _ _).symm
  have hcard : (Finset.univ : Finset κ).card = (r₀ * s₀) ^ P.parts.card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_coe, mul_comm]
  rw [hT_eq, ← hcard]
  refine hasRRankLe_sum Finset.univ G fun φ _ => ?_
  rw [hasRRankOne_def]
  refine ⟨P ⊓ Q, mem_familyInf.mpr
    ⟨P, Finset.mem_singleton_self P, Q, Finset.mem_singleton_self Q, rfl⟩, ?_⟩
  exact hasPartRankOne_inf_of_glued_prod hs P Q b (coeff φ)
    (fun J₁ => (φ J₁).1) (fun J₁ => uVal J₁ (φ J₁).2)

/-- Number of parts of a partition of `s` is at most `s.card`. -/
private theorem card_parts_le_card {s : Finset ι} (P : Finpartition s) :
    P.parts.card ≤ s.card := by
  calc
    P.parts.card = ∑ _J ∈ P.parts, 1 := by simp
    _ ≤ ∑ J ∈ P.parts, J.card :=
          Finset.sum_le_sum fun J hJ => (P.nonempty_of_mem_parts hJ).card_pos
    _ = (P.parts.biUnion id).card :=
          (Finset.card_biUnion fun J₁ hJ₁ J₂ hJ₂ hne => P.disjoint hJ₁ hJ₂ hne).symm
    _ ≤ s.card := Finset.card_le_card fun x hx => by
          rcases Finset.mem_biUnion.mp hx with ⟨J, hJ, hxJ⟩
          exact P.subset hJ hxJ

/-- Single-partition boundedness (upper-bound form): if `rRank {P} T ≤ r` and `rRank {Q} T ≤ s'`,
then `rRank (familyInf {P} {Q}) T ≤ (r * s') ^ P.parts.card`. -/
theorem one_partition_boundedness_le [Field F] [∀ j, Finite (X j)]
    {s : Finset ι} (hs : 2 ≤ s.card) (P Q : Finpartition s) {r s' : ℕ} {T : Tensor X F s}
    (hP : rRank {P} T ≤ r) (hQ : rRank {Q} T ≤ s') :
    rRank (familyInf {P} {Q}) T ≤ (r * s') ^ P.parts.card := by
  have hsne : s.Nonempty := Finset.card_pos.mp (by omega)
  have h1 := rRank_le_of_hasRRankLe (hasRRankLe_singleton_inf_of_minimal hsne P Q T)
  exact h1.trans (Nat.pow_le_pow_left (Nat.mul_le_mul hP hQ) P.parts.card)

/-- Single-partition boundedness: if `T` has `{P}`-rank `r` and `{Q}`-rank `s'`, then its
`({P} ∧ {Q})`-rank is at most `(r * s') ^ P.parts.card ≤ (r * s') ^ s.card`. -/
theorem one_partition_boundedness [Field F] [∀ j, Finite (X j)]
    {s : Finset ι} (hs : 2 ≤ s.card) (P Q : Finpartition s) {r s' : ℕ} {T : Tensor X F s}
    (hP : rRank {P} T = r) (hQ : rRank {Q} T = s') :
    rRank (familyInf {P} {Q}) T ≤ (r * s') ^ P.parts.card ∧
      (r * s') ^ P.parts.card ≤ (r * s') ^ s.card := by
  refine ⟨one_partition_boundedness_le hs P Q hP.le hQ.le, ?_⟩
  have hsne : s.Nonempty := Finset.card_pos.mp (by omega)
  have hparts_pos : 1 ≤ P.parts.card := (P.parts_nonempty hsne.ne_empty).card_pos
  have hparts_le : P.parts.card ≤ s.card := card_parts_le_card P
  rcases Nat.eq_zero_or_pos (r * s') with hzero | hpos
  · rw [hzero, zero_pow (by omega), zero_pow (by omega)]
  · exact Nat.pow_le_pow_right hpos hparts_le

end OnePartitionBoundedness

section FlatteningRankExample

variable {F : Type*}

/-- Nonemptiness of the `j`-flattening partition family on `Finset.univ : Finset (Fin d)` for
`2 ≤ d`. -/
private theorem R_flat_univ_nonempty {d : ℕ} (hd : 2 ≤ d) (j : Fin d) :
    (R_flat (Finset.univ : Finset (Fin d)) j).Nonempty := by
  let J : Finset (Fin d) := {j}
  have hJs : J ⊆ Finset.univ := Finset.subset_univ J
  have hJne : J.Nonempty := Finset.singleton_nonempty j
  have hcomp : ((Finset.univ : Finset (Fin d)) \ J).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have hcard := Finset.card_sdiff_of_subset hJs
    rw [he, Finset.card_empty, Finset.card_univ, Fintype.card_fin] at hcard
    have : J.card = 1 := Finset.card_singleton j
    omega
  let P : Finpartition (Finset.univ : Finset (Fin d)) :=
    extendBipartition hJs (⊤ : Finpartition (Finset.univ \ J)) (⊤ : Finpartition J)
  have htopC : (⊤ : Finpartition (Finset.univ \ J)).parts = {Finset.univ \ J} := by
    apply Finset.Subset.antisymm (Finpartition.parts_top_subset _)
    rcases (⊤ : Finpartition (Finset.univ \ J)).parts_nonempty hcomp.ne_empty with ⟨K, hK⟩
    have hKeq : K = Finset.univ \ J := Finset.mem_singleton.mp (Finpartition.parts_top_subset _ hK)
    exact Finset.singleton_subset_iff.mpr (hKeq ▸ hK)
  have htopJ : (⊤ : Finpartition J).parts = {J} := by
    apply Finset.Subset.antisymm (Finpartition.parts_top_subset _)
    rcases (⊤ : Finpartition J).parts_nonempty hJne.ne_empty with ⟨K, hK⟩
    have hKeq : K = J := Finset.mem_singleton.mp (Finpartition.parts_top_subset _ hK)
    exact Finset.singleton_subset_iff.mpr (hKeq ▸ hK)
  have hparts : P.parts = {Finset.univ \ J, J} := by
    simp only [P, parts_extendBipartition, htopC, htopJ, Finset.union_singleton,
      Finset.pair_comm]
  have hne : (Finset.univ \ J : Finset (Fin d)) ≠ J := by
    intro heq
    have hmem : j ∈ (Finset.univ \ J : Finset (Fin d)) := by
      rw [heq]; exact Finset.mem_singleton_self j
    exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_singleton_self j)
  refine ⟨P, mem_R_flat.mpr ⟨?_, ?_⟩⟩
  · rw [hparts, Finset.card_pair hne]
  · rw [hparts]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self J)

/-- Extract a raw `j`-flattening decomposition on `∀ l : Fin d, X l` from
`HasRRankLe (R_flat ...)`. -/
private theorem exists_flattening_decomp [CommSemiring F] {d : ℕ} {X : Fin d → Type*}
    {j : Fin d} {k : ℕ} {T : Tensor X F Finset.univ}
    (hT : HasRRankLe (R_flat (Finset.univ : Finset (Fin d)) j) k T) :
    ∃ (a : Fin k → (X j → F)) (b : Fin k → ((∀ l : Fin d, X l) → F)),
      (∀ i x u, b i (Function.update x j u) = b i x) ∧
      ∀ x : ∀ l : Fin d, X l,
        T (fun l => x l.1) = ∑ i : Fin k, a i (x j) * b i x := by
  rw [hasRRankLe_def] at hT
  rcases hT with ⟨f, hf, rfl⟩
  have hex : ∀ i : Fin k, ∃ (a : X j → F) (b : (∀ l : Fin d, X l) → F),
      (∀ x u, b (Function.update x j u) = b x) ∧
      ∀ x : ∀ l : Fin d, X l, f i (fun l => x l.1) = a (x j) * b x := by
    intro i
    rcases (hasRRankOne_def _ _).mp (hf i) with ⟨P, hP, hPf⟩
    rcases mem_R_flat.mp hP with ⟨hcard2, hjmem⟩
    rcases (hasPartRankOne_def P (f i)).mp hPf with ⟨g, hg⟩
    have herase : (P.parts.erase ({j} : Finset (Fin d))).card = 1 := by
      rw [Finset.card_erase_of_mem hjmem, hcard2]
    rcases Finset.card_eq_one.mp herase with ⟨K, hKeq⟩
    have hKparts : K ∈ P.parts :=
      Finset.mem_of_mem_erase (by rw [hKeq]; exact Finset.mem_singleton_self K)
    have hne : ({j} : Finset (Fin d)) ≠ K := by
      intro heq
      have : ({j} : Finset (Fin d)) ∈ P.parts.erase {j} := by
        rw [hKeq, heq]; exact Finset.mem_singleton_self K
      exact Finset.notMem_erase _ _ this
    have hjnotK : j ∉ K :=
      Finset.disjoint_left.mp (P.disjoint hjmem hKparts hne) (Finset.mem_singleton_self j)
    let pJ : P.parts := ⟨{j}, hjmem⟩
    let pK : P.parts := ⟨K, hKparts⟩
    have hpne : pJ ≠ pK := fun h => hne (congrArg Subtype.val h)
    have huniv : (Finset.univ : Finset P.parts) = {pJ, pK} := by
      ext L
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hL : L.1 ∈ insert ({j} : Finset (Fin d)) (P.parts.erase {j}) := by
        rw [Finset.insert_erase hjmem]; exact L.2
      rw [hKeq] at hL
      rcases Finset.mem_insert.mp hL with h1 | h2
      · exact Or.inl (Subtype.ext h1)
      · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp h2))
    refine ⟨fun u => g pJ (fun l => cast (congrArg X (Finset.mem_singleton.mp l.2).symm) u),
      fun x => g pK (fun l => x l.1), ?_, fun x => ?_⟩
    · intro x u
      dsimp only
      congr 1
      funext l
      have hlj : l.1 ≠ j := fun h => hjnotK (by rw [← h]; exact l.2)
      rw [Function.update_of_ne hlj]
    · rw [hg, huniv, Finset.prod_pair hpne]
      congr 1
      · congr 1
        funext l
        rcases l with ⟨l, hl⟩
        have hlj : l = j := Finset.mem_singleton.mp hl
        subst hlj
        rw [restrict_apply]
        rfl
      · congr 1
        funext l
        rw [restrict_apply]
  choose a b hb hfx using hex
  refine ⟨a, b, hb, fun x => ?_⟩
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hfx i x

/-- Reduce a `j`-flattening decomposition so that the univariate factors `a` are linearly
independent while preserving coordinate-`j` independence of `b`. -/
private theorem reduce_flattening_linearIndependent [Field F] {d : ℕ} {X : Fin d → Type*}
    {j : Fin d} :
    ∀ {n : ℕ} (a₀ : Fin n → (X j → F)) (b₀ : Fin n → ((∀ l : Fin d, X l) → F)),
      (∀ i x u, b₀ i (Function.update x j u) = b₀ i x) →
      ∃ (r : ℕ) (a : Fin r → (X j → F)) (b : Fin r → ((∀ l : Fin d, X l) → F)),
        r ≤ n ∧ LinearIndependent F a ∧
        (∀ i x u, b i (Function.update x j u) = b i x) ∧
        ∀ x, ∑ i : Fin n, a₀ i (x j) * b₀ i x = ∑ i : Fin r, a i (x j) * b i x := by
  intro n
  induction n with
  | zero =>
    intro a₀ b₀ hb₀
    exact ⟨0, a₀, b₀, le_rfl, linearIndependent_empty_type, hb₀, fun _ => rfl⟩
  | succ m ih =>
    intro a₀ b₀ hb₀
    by_cases hli : LinearIndependent F a₀
    · exact ⟨m + 1, a₀, b₀, le_rfl, hli, hb₀, fun _ => rfl⟩
    · rw [Fintype.not_linearIndependent_iff] at hli
      rcases hli with ⟨c, hsum, i₀, hc₀⟩
      have ha₀i : a₀ i₀ =
          ∑ k : Fin m, (-(c i₀)⁻¹ * c (i₀.succAbove k)) • a₀ (i₀.succAbove k) := by
        have hsplit : c i₀ • a₀ i₀ + ∑ k : Fin m, c (i₀.succAbove k) • a₀ (i₀.succAbove k) = 0 := by
          rwa [← Fin.sum_univ_succAbove (fun i => c i • a₀ i) i₀]
        have h1 : c i₀ • a₀ i₀ = -(∑ k : Fin m, c (i₀.succAbove k) • a₀ (i₀.succAbove k)) :=
          eq_neg_of_add_eq_zero_left hsplit
        have h2 := congrArg ((c i₀)⁻¹ • ·) h1
        rw [smul_smul, inv_mul_cancel₀ hc₀, one_smul, smul_neg, ← neg_smul, Finset.smul_sum] at h2
        rw [h2]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_smul]
      let a₁ : Fin m → (X j → F) := fun k => a₀ (i₀.succAbove k)
      let b₁ : Fin m → ((∀ l : Fin d, X l) → F) := fun k x =>
        b₀ (i₀.succAbove k) x + (-(c i₀)⁻¹ * c (i₀.succAbove k)) * b₀ i₀ x
      have hb₁ : ∀ k x u, b₁ k (Function.update x j u) = b₁ k x := by
        intro k x u
        simp only [b₁, hb₀]
      have hEq : ∀ x, ∑ i : Fin (m + 1), a₀ i (x j) * b₀ i x =
          ∑ k : Fin m, a₁ k (x j) * b₁ k x := by
        intro x
        rw [Fin.sum_univ_succAbove (fun i => a₀ i (x j) * b₀ i x) i₀]
        simp only [a₁, b₁]
        rw [ha₀i, Finset.sum_apply, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      rcases ih a₁ b₁ hb₁ with ⟨r, a, b, hrm, hli', hb', hred⟩
      exact ⟨r, a, b, hrm.trans (Nat.le_succ m), hli', hb', fun x => (hEq x).trans (hred x)⟩

/-- Sequential contraction of a function `g` on `∀ l : Fin d, X l` against univariate dual
functions `astar` on the first `m` coordinates. -/
private def contractPrefix [CommSemiring F] {d : ℕ} {X : Fin d → Type*} [∀ j, Fintype (X j)]
    {r : Fin (d - 1) → ℕ}
    (astar : ∀ j : Fin (d - 1), Fin (r j) → (X ⟨j.val, by omega⟩ → F)) :
    ∀ (m : ℕ) (hm : m ≤ d - 1),
      (∀ t : Fin m, Fin (r ⟨t.val, by omega⟩)) →
      ((∀ l : Fin d, X l) → F) → ((∀ l : Fin d, X l) → F)
  | 0, _, _, g, x => g x
  | m + 1, hm, φ, g, x =>
      let j : Fin (d - 1) := ⟨m, by omega⟩
      let t : Fin d := ⟨m, by omega⟩
      ∑ u : X t,
        astar j (φ (Fin.last m)) u *
          contractPrefix astar m (by omega) (fun k => φ k.castSucc) g (Function.update x t u)

/-- `contractPrefix` eliminates dependence on all coordinates `< m`. -/
private theorem contractPrefix_update_lt [CommSemiring F] {d : ℕ} {X : Fin d → Type*}
    [∀ j, Fintype (X j)] {r : Fin (d - 1) → ℕ}
    (astar : ∀ j : Fin (d - 1), Fin (r j) → (X ⟨j.val, by omega⟩ → F)) :
    ∀ (m : ℕ) (hm : m ≤ d - 1) (φ : ∀ t : Fin m, Fin (r ⟨t.val, by omega⟩))
      (g : (∀ l : Fin d, X l) → F) (x : ∀ l : Fin d, X l) (t : Fin d),
      t.val < m → ∀ u : X t,
        contractPrefix astar m hm φ g (Function.update x t u) =
          contractPrefix astar m hm φ g x
  | 0, _, _, _, _, _, ht, _ => by omega
  | m + 1, hm, φ, g, x, t, ht, u => by
      simp only [contractPrefix]
      refine Finset.sum_congr rfl fun v _ => ?_
      congr 1
      by_cases htm : t.val = m
      · rcases t with ⟨tv, htv⟩
        dsimp only at htm
        subst htm
        rw [Function.update_idem]
      · have hne : (⟨m, by omega⟩ : Fin d) ≠ t := fun h => htm (congrArg Fin.val h).symm
        rw [Function.update_comm hne.symm]
        exact contractPrefix_update_lt astar m (by omega) (fun k => φ k.castSucc) g
          (Function.update x ⟨m, by omega⟩ v) t (by omega) u

/-- `contractPrefix` preserves independence of any coordinate `t` with `m ≤ t.val`. -/
private theorem contractPrefix_update_ge [CommSemiring F] {d : ℕ} {X : Fin d → Type*}
    [∀ j, Fintype (X j)] {r : Fin (d - 1) → ℕ}
    (astar : ∀ j : Fin (d - 1), Fin (r j) → (X ⟨j.val, by omega⟩ → F)) :
    ∀ (m : ℕ) (hm : m ≤ d - 1) (φ : ∀ t : Fin m, Fin (r ⟨t.val, by omega⟩))
      (g : (∀ l : Fin d, X l) → F) (t : Fin d),
      m ≤ t.val → (∀ x u, g (Function.update x t u) = g x) →
      ∀ x u, contractPrefix astar m hm φ g (Function.update x t u) =
        contractPrefix astar m hm φ g x
  | 0, _, _, _, _, _, hg, x, u => hg x u
  | m + 1, hm, φ, g, t, ht, hg, x, u => by
      simp only [contractPrefix]
      refine Finset.sum_congr rfl fun v _ => ?_
      congr 1
      have hne : (⟨m, by omega⟩ : Fin d) ≠ t := fun h => by
        have hv : m = t.val := congrArg Fin.val h
        omega
      rw [Function.update_comm hne.symm]
      exact contractPrefix_update_ge astar m (by omega) (fun k => φ k.castSucc) g t (by omega) hg
        (Function.update x ⟨m, by omega⟩ v) u

/-- `contractPrefix` commutes with finite sums of functions. -/
private theorem contractPrefix_sum [CommSemiring F] {d : ℕ} {X : Fin d → Type*}
    [∀ j, Fintype (X j)] {r : Fin (d - 1) → ℕ}
    (astar : ∀ j : Fin (d - 1), Fin (r j) → (X ⟨j.val, by omega⟩ → F))
    {κ : Type*} (s : Finset κ) :
    ∀ (m : ℕ) (hm : m ≤ d - 1) (φ : ∀ t : Fin m, Fin (r ⟨t.val, by omega⟩))
      (g : κ → (∀ l : Fin d, X l) → F) (x : ∀ l : Fin d, X l),
      contractPrefix astar m hm φ (fun y => ∑ k ∈ s, g k y) x =
        ∑ k ∈ s, contractPrefix astar m hm φ (g k) x
  | 0, _, _, _, _ => rfl
  | m + 1, hm, φ, g, x => by
      simp only [contractPrefix]
      calc
        ∑ u : X ⟨m, by omega⟩, astar ⟨m, by omega⟩ (φ (Fin.last m)) u *
            contractPrefix astar m (by omega) (fun k => φ k.castSucc)
              (fun y => ∑ k ∈ s, g k y) (Function.update x ⟨m, by omega⟩ u)
            = ∑ u : X ⟨m, by omega⟩, ∑ k ∈ s,
                astar ⟨m, by omega⟩ (φ (Fin.last m)) u *
                  contractPrefix astar m (by omega) (fun k => φ k.castSucc)
                    (g k) (Function.update x ⟨m, by omega⟩ u) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [contractPrefix_sum astar s m (by omega), Finset.mul_sum]
        _ = ∑ k ∈ s, ∑ u : X ⟨m, by omega⟩,
              astar ⟨m, by omega⟩ (φ (Fin.last m)) u *
                contractPrefix astar m (by omega) (fun k => φ k.castSucc)
                  (g k) (Function.update x ⟨m, by omega⟩ u) := Finset.sum_comm

/-- A factor independent of coordinates `< m` pulls out of `contractPrefix`. -/
private theorem contractPrefix_mul_left [CommSemiring F] {d : ℕ} {X : Fin d → Type*}
    [∀ j, Fintype (X j)] {r : Fin (d - 1) → ℕ}
    (astar : ∀ j : Fin (d - 1), Fin (r j) → (X ⟨j.val, by omega⟩ → F)) :
    ∀ (m : ℕ) (hm : m ≤ d - 1) (φ : ∀ t : Fin m, Fin (r ⟨t.val, by omega⟩))
      (h g : (∀ l : Fin d, X l) → F),
      (∀ x (t : Fin d), t.val < m → ∀ u, h (Function.update x t u) = h x) →
      ∀ x, contractPrefix astar m hm φ (fun y => h y * g y) x =
        h x * contractPrefix astar m hm φ g x
  | 0, _, _, _, _, _, _ => rfl
  | m + 1, hm, φ, h, g, hh, x => by
      simp only [contractPrefix]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [contractPrefix_mul_left astar m (by omega) (fun k => φ k.castSucc) h g
        (fun y t ht => hh y t (by omega))]
      rw [hh x ⟨m, by omega⟩ (Nat.lt_succ_self m) u]
      ring

/-- Orthogonality of `contractPrefix` on the product of univariate basis families `a`. -/
private theorem contractPrefix_prod_mul [CommSemiring F] {d : ℕ} {X : Fin d → Type*}
    [∀ j, Fintype (X j)] {r : Fin (d - 1) → ℕ}
    (a : ∀ j : Fin (d - 1), Fin (r j) → (X ⟨j.val, by omega⟩ → F))
    (astar : ∀ j : Fin (d - 1), Fin (r j) → (X ⟨j.val, by omega⟩ → F))
    (hdual : ∀ (j : Fin (d - 1)) (p q : Fin (r j)),
      ∑ u : X ⟨j.val, by omega⟩, astar j p u * a j q u = if p = q then 1 else 0) :
    ∀ (m : ℕ) (hm : m ≤ d - 1)
      (φ ψ : ∀ t : Fin m, Fin (r ⟨t.val, by omega⟩))
      (h : (∀ l : Fin d, X l) → F),
      (∀ x (t : Fin d), t.val < m → ∀ u, h (Function.update x t u) = h x) →
      ∀ x, contractPrefix astar m hm φ
          (fun y => (∏ t : Fin m, a ⟨t.val, by omega⟩ (ψ t) (y ⟨t.val, by omega⟩)) * h y) x =
        (if φ = ψ then 1 else 0) * h x
  | 0, _, φ, ψ, _, _, x => by
      have heq : φ = ψ := funext fun t => Fin.elim0 t
      simp [contractPrefix, heq]
  | m + 1, hm, φ, ψ, h, hh, x => by
      simp only [contractPrefix]
      let h' : (∀ l : Fin d, X l) → F := fun y =>
        a ⟨m, by omega⟩ (ψ (Fin.last m)) (y ⟨m, by omega⟩) * h y
      have hh' : ∀ y (t : Fin d), t.val < m → ∀ u, h' (Function.update y t u) = h' y := by
        intro y t ht u
        have hne : (⟨m, by omega⟩ : Fin d) ≠ t := fun heq => by
          have hv : m = t.val := congrArg Fin.val heq
          omega
        simp only [h', Function.update_of_ne hne, hh y t (by omega) u]
      have hsplit : ∀ y : ∀ l : Fin d, X l,
          (∏ t : Fin (m + 1), a ⟨t.val, by omega⟩ (ψ t) (y ⟨t.val, by omega⟩)) * h y =
            (∏ t : Fin m, a ⟨t.val, by omega⟩ (ψ t.castSucc) (y ⟨t.val, by omega⟩)) * h' y := by
        intro y
        rw [Fin.prod_univ_castSucc, mul_assoc]
        rfl
      simp_rw [hsplit]
      calc
        ∑ u : X ⟨m, by omega⟩, astar ⟨m, by omega⟩ (φ (Fin.last m)) u *
            contractPrefix astar m (by omega) (fun k => φ k.castSucc)
              (fun y => (∏ t : Fin m, a ⟨t.val, by omega⟩ (ψ t.castSucc) (y ⟨t.val, by omega⟩)) *
                h' y)
              (Function.update x ⟨m, by omega⟩ u)
            = ∑ u : X ⟨m, by omega⟩, astar ⟨m, by omega⟩ (φ (Fin.last m)) u *
                ((if (fun k : Fin m => φ k.castSucc) = (fun k : Fin m => ψ k.castSucc)
                  then (1 : F) else 0) * h' (Function.update x ⟨m, by omega⟩ u)) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [contractPrefix_prod_mul a astar hdual m (by omega)
                (fun k => φ k.castSucc) (fun k => ψ k.castSucc) h' hh']
        _ = (if (fun k : Fin m => φ k.castSucc) = (fun k : Fin m => ψ k.castSucc)
              then (1 : F) else 0) *
            ((∑ u : X ⟨m, by omega⟩,
              astar ⟨m, by omega⟩ (φ (Fin.last m)) u * a ⟨m, by omega⟩ (ψ (Fin.last m)) u) *
              h x) := by
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ => ?_
              simp only [h', Function.update_self, hh x ⟨m, by omega⟩ (Nat.lt_succ_self m) u]
              ring
        _ = (if (fun k : Fin m => φ k.castSucc) = (fun k : Fin m => ψ k.castSucc)
              then (1 : F) else 0) *
            ((if φ (Fin.last m) = ψ (Fin.last m) then (1 : F) else 0) * h x) := by
              rw [hdual ⟨m, by omega⟩ (φ (Fin.last m)) (ψ (Fin.last m))]
        _ = (if φ = ψ then 1 else 0) * h x := by
              rw [← mul_assoc]
              congr 1
              have hiff : φ = ψ ↔
                  (fun k : Fin m => φ k.castSucc) = (fun k : Fin m => ψ k.castSucc) ∧
                    φ (Fin.last m) = ψ (Fin.last m) := by
                constructor
                · rintro rfl; exact ⟨rfl, rfl⟩
                · rintro ⟨h1, h2⟩
                  funext t
                  refine Fin.lastCases h2 (fun k => congrFun h1 k) t
              by_cases h1 : (fun k : Fin m => φ k.castSucc) = (fun k : Fin m => ψ k.castSucc)
              · by_cases h2 : φ (Fin.last m) = ψ (Fin.last m)
                · have hφψ : φ = ψ := hiff.mpr ⟨h1, h2⟩
                  simp [hφψ]
                · have hne : φ ≠ ψ := fun h => h2 (hiff.mp h).2
                  simp [h1, h2, hne]
              · have hne : φ ≠ ψ := fun h => h1 (hiff.mp h).1
                simp [h1, hne]

/-- If `g` is invariant under updates on all coordinates `< m`, then `g x = g y` whenever `x` and
`y` agree on all coordinates `≥ m`. -/
private theorem eq_of_update_lt_invariant {d : ℕ} {X : Fin d → Type*} {α : Type*}
    (g : (∀ l : Fin d, X l) → α) :
    ∀ (m : ℕ),
      (∀ x (t : Fin d), t.val < m → ∀ u, g (Function.update x t u) = g x) →
      ∀ x y : ∀ l : Fin d, X l, (∀ t : Fin d, m ≤ t.val → x t = y t) → g x = g y
  | 0, _, x, y, hxy => by
      have : x = y := funext fun t => hxy t (Nat.zero_le _)
      rw [this]
  | m + 1, hg, x, y, hxy => by
      by_cases hm : m < d
      · let t₀ : Fin d := ⟨m, hm⟩
        have hstep : g (Function.update x t₀ (y t₀)) = g x :=
          hg x t₀ (Nat.lt_succ_self m) (y t₀)
        rw [← hstep]
        refine eq_of_update_lt_invariant g m (fun z t ht => hg z t (by omega))
          (Function.update x t₀ (y t₀)) y fun t ht => ?_
        by_cases hteq : t = t₀
        · subst hteq; simp
        · rw [Function.update_of_ne hteq]
          have hgt : m + 1 ≤ t.val := by
            have hne : t.val ≠ m := fun h => hteq (Fin.ext h)
            omega
          exact hxy t hgt
      · refine eq_of_update_lt_invariant g m (fun z t ht => hg z t (by omega)) x y fun t ht => ?_
        omega

/-- A product of `d` univariate functions has `{⊥}`-rank at most `1` on `Finset.univ`. -/
private theorem hasPartRankOne_bot_prod [CommMonoid F] {d : ℕ} {X : Fin d → Type*}
    (f : ∀ j : Fin d, X j → F) :
    HasPartRankOne (⊥ : Finpartition (Finset.univ : Finset (Fin d)))
      (fun x => ∏ j : Fin d, f j (x ⟨j, Finset.mem_univ j⟩)) := by
  rw [hasPartRankOne_def]
  have hex : ∀ K : (⊥ : Finpartition (Finset.univ : Finset (Fin d))).parts,
      ∃ j : Fin d, ({j} : Finset (Fin d)) = K.1 := by
    rintro ⟨K, hK⟩
    rw [Finpartition.parts_bot, Finset.mem_map] at hK
    rcases hK with ⟨j, _, hj⟩
    exact ⟨j, hj⟩
  choose idx hidx using hex
  refine ⟨fun K z => f (idx K) (z ⟨idx K, by rw [← hidx K]; exact Finset.mem_singleton_self _⟩),
    fun x => ?_⟩
  symm
  refine Finset.prod_bij (fun K _ => idx K) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro K₁ _ K₂ _ h
    apply Subtype.ext
    rw [← hidx K₁, ← hidx K₂, h]
  · intro j _
    let K : (⊥ : Finpartition (Finset.univ : Finset (Fin d))).parts :=
      ⟨{j}, by
        rw [Finpartition.parts_bot, Finset.mem_map]
        exact ⟨j, Finset.mem_univ j, rfl⟩⟩
    refine ⟨K, Finset.mem_univ K, ?_⟩
    exact Finset.singleton_injective (hidx K)
  · intro K _
    simp only [restrict_apply]

/-- Split a product over `Fin d` (`1 ≤ d`) into the first `d - 1` factors and the last factor. -/
private theorem fin_prod_split_last [CommMonoid F] {d : ℕ} (hd : 1 ≤ d) (g : Fin d → F) :
    (∏ j : Fin d, g j) =
      (∏ t : Fin (d - 1), g ⟨t.val, by omega⟩) * g ⟨d - 1, by omega⟩ := by
  cases d with
  | zero => omega
  | succ n =>
    rw [Fin.prod_univ_castSucc]
    congr 1

/-- Flattening ranks bound tensor rank: if an order-`d` tensor `T` (`d ≥ 3`) has `j`-flattening
rank at most `k j` for every `0 ≤ j < d - 1`, then its tensor rank is at most
`∏ j : Fin (d - 1), k j`. -/
theorem example2_flattening_ranks_bound_tensorRank [Field F] {d : ℕ} (hd : 3 ≤ d)
    {X : Fin d → Type*} [∀ j, Finite (X j)] (k : Fin d → ℕ) (T : Tensor X F Finset.univ)
    (hflat : ∀ j : Fin d, j.val + 1 < d → flatteningRank j T ≤ k j) :
    tensorRank T ≤ ∏ j : Fin (d - 1), k ⟨j.val, by omega⟩ := by
  have : ∀ j, Fintype (X j) := fun j => Fintype.ofFinite (X j)
  by_cases hne : ∀ j : Fin d, Nonempty (X j)
  · have hsne : (Finset.univ : Finset (Fin d)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hstep_raw : ∀ j : Fin (d - 1),
        ∃ (r : ℕ) (a : Fin r → (X ⟨j.val, by omega⟩ → F))
          (b : Fin r → ((∀ l : Fin d, X l) → F)),
          r ≤ k ⟨j.val, by omega⟩ ∧
          LinearIndependent F a ∧
          (∀ i x (u : X ⟨j.val, by omega⟩),
            b i (Function.update x ⟨j.val, by omega⟩ u) = b i x) ∧
          ∀ x : ∀ l : Fin d, X l,
            T (fun l => x l.1) = ∑ i : Fin r, a i (x ⟨j.val, by omega⟩) * b i x := by
      intro j
      let j' : Fin d := ⟨j.val, by omega⟩
      have hle : rRank (R_flat Finset.univ j') T ≤ k j' := by
        rw [← flatteningRank_def]
        exact hflat j' (show j.val + 1 < d by omega)
      have hdec := (rRank_le_iff hsne (R_flat_univ_nonempty (by omega) j')).mp hle
      rcases exists_flattening_decomp hdec with ⟨a₀, b₀, hb₀, hT₀⟩
      rcases reduce_flattening_linearIndependent a₀ b₀ hb₀ with ⟨r, a, b, hr, hli, hb, hEq⟩
      exact ⟨r, a, b, hr, hli, hb, fun x => (hT₀ x).trans (hEq x)⟩
    choose r a b hr hli hb hTb using hstep_raw
    have hdual_ex : ∀ j : Fin (d - 1),
        ∃ astar : Fin (r j) → (X ⟨j.val, by omega⟩ → F),
          ∀ p q : Fin (r j),
            ∑ u : X ⟨j.val, by omega⟩, astar p u * a j q u = if p = q then 1 else 0 := by
      intro j
      rcases exists_dual_family_supported (a j) (hli j) with ⟨_, astar, _, _, hdu⟩
      exact ⟨astar, hdu⟩
    choose astar hdual using hdual_ex
    have hind : ∀ (m : ℕ) (hm : m ≤ d - 1),
        ∃ B : (∀ t : Fin m, Fin (r ⟨t.val, by omega⟩)) → ((∀ l : Fin d, X l) → F),
          (∀ φ x (t : Fin d), t.val < m → ∀ u, B φ (Function.update x t u) = B φ x) ∧
          ∀ x : ∀ l : Fin d, X l,
            T (fun l => x l.1) =
              ∑ φ : ∀ t : Fin m, Fin (r ⟨t.val, by omega⟩),
                (∏ t : Fin m, a ⟨t.val, by omega⟩ (φ t) (x ⟨t.val, by omega⟩)) * B φ x := by
      intro m
      induction m with
      | zero =>
        intro _
        refine ⟨fun _ x => T (fun l => x l.1), fun _ _ _ ht => by omega, fun x => ?_⟩
        rw [Fintype.sum_unique]
        simp
      | succ m ih =>
        intro hm
        rcases ih (by omega) with ⟨Bm, hBm_inv, hBm_eq⟩
        let jm : Fin (d - 1) := ⟨m, by omega⟩
        let tm : Fin d := ⟨m, by omega⟩
        let Bnext : (∀ t : Fin (m + 1), Fin (r ⟨t.val, by omega⟩)) →
            ((∀ l : Fin d, X l) → F) := fun ψ =>
          contractPrefix astar m (by omega) (fun t => ψ t.castSucc) (b jm (ψ (Fin.last m)))
        refine ⟨Bnext, ?_, ?_⟩
        · intro ψ x t ht u
          by_cases htm : t.val < m
          · exact contractPrefix_update_lt astar m (by omega) (fun k => ψ k.castSucc)
              (b jm (ψ (Fin.last m))) x t htm u
          · have hteq : t = tm := Fin.ext (show t.val = m by omega)
            subst hteq
            exact contractPrefix_update_ge astar m (by omega) (fun k => ψ k.castSucc)
              (b jm (ψ (Fin.last m))) tm le_rfl (hb jm (ψ (Fin.last m))) x u
        · have hBm_contract : ∀ (φ : ∀ t : Fin m, Fin (r ⟨t.val, by omega⟩))
              (x : ∀ l : Fin d, X l),
              Bm φ x = ∑ q : Fin (r jm),
                a jm q (x tm) * contractPrefix astar m (by omega) φ (b jm q) x := by
            intro φ x
            have hL : contractPrefix astar m (by omega) φ (fun y => T (fun l => y l.1)) x =
                Bm φ x := by
              calc
                contractPrefix astar m (by omega) φ (fun y => T (fun l => y l.1)) x
                    = contractPrefix astar m (by omega) φ
                        (fun y => ∑ ψ : ∀ t : Fin m, Fin (r ⟨t.val, by omega⟩),
                          (∏ t : Fin m, a ⟨t.val, by omega⟩ (ψ t) (y ⟨t.val, by omega⟩)) *
                            Bm ψ y) x := by
                      congr 1; funext y; exact hBm_eq y
                _ = ∑ ψ : ∀ t : Fin m, Fin (r ⟨t.val, by omega⟩),
                      contractPrefix astar m (by omega) φ
                        (fun y => (∏ t : Fin m, a ⟨t.val, by omega⟩ (ψ t) (y ⟨t.val, by omega⟩)) *
                          Bm ψ y) x :=
                      contractPrefix_sum astar Finset.univ m (by omega) φ _ x
                _ = ∑ ψ : ∀ t : Fin m, Fin (r ⟨t.val, by omega⟩),
                      (if φ = ψ then 1 else 0) * Bm ψ x := by
                      refine Finset.sum_congr rfl fun ψ _ =>
                        contractPrefix_prod_mul a astar hdual m (by omega) φ ψ (Bm ψ)
                          (hBm_inv ψ) x
                _ = Bm φ x := by simp
            have hR : contractPrefix astar m (by omega) φ (fun y => T (fun l => y l.1)) x =
                ∑ q : Fin (r jm),
                  a jm q (x tm) * contractPrefix astar m (by omega) φ (b jm q) x := by
              calc
                contractPrefix astar m (by omega) φ (fun y => T (fun l => y l.1)) x
                    = contractPrefix astar m (by omega) φ
                        (fun y => ∑ q : Fin (r jm), a jm q (y tm) * b jm q y) x := by
                      congr 1; funext y; exact hTb jm y
                _ = ∑ q : Fin (r jm),
                      contractPrefix astar m (by omega) φ
                        (fun y => a jm q (y tm) * b jm q y) x :=
                      contractPrefix_sum astar Finset.univ m (by omega) φ _ x
                _ = ∑ q : Fin (r jm),
                      a jm q (x tm) * contractPrefix astar m (by omega) φ (b jm q) x := by
                      refine Finset.sum_congr rfl fun q _ =>
                        contractPrefix_mul_left astar m (by omega) φ
                          (fun y => a jm q (y tm)) (b jm q) (fun y t ht u => by
                            have hne : tm ≠ t := fun h => by
                              have hv : m = t.val := congrArg Fin.val h
                              omega
                            simp [Function.update_of_ne hne]) x
            exact hL.symm.trans hR
          intro x
          let e : (∀ t : Fin (m + 1), Fin (r ⟨t.val, by omega⟩)) ≃
              (∀ t : Fin m, Fin (r ⟨t.val, by omega⟩)) × Fin (r jm) :=
            { toFun := fun ψ => (fun t => ψ t.castSucc, ψ (Fin.last m))
              invFun := fun p t => Fin.lastCases p.2 p.1 t
              left_inv := fun ψ => by
                funext t
                refine Fin.lastCases (by simp) (fun k => by simp) t
              right_inv := fun p => Prod.ext (funext fun k => by simp) (by simp) }
          calc
            T (fun l => x l.1)
                = ∑ φ : ∀ t : Fin m, Fin (r ⟨t.val, by omega⟩),
                    (∏ t : Fin m, a ⟨t.val, by omega⟩ (φ t) (x ⟨t.val, by omega⟩)) *
                      ∑ q : Fin (r jm),
                        a jm q (x tm) * contractPrefix astar m (by omega) φ (b jm q) x := by
                  rw [hBm_eq x]
                  refine Finset.sum_congr rfl fun φ _ => by rw [hBm_contract φ x]
            _ = ∑ φ : ∀ t : Fin m, Fin (r ⟨t.val, by omega⟩), ∑ q : Fin (r jm),
                  ((∏ t : Fin m, a ⟨t.val, by omega⟩ (φ t) (x ⟨t.val, by omega⟩)) *
                    a jm q (x tm)) * contractPrefix astar m (by omega) φ (b jm q) x := by
                  refine Finset.sum_congr rfl fun φ _ => ?_
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun q _ => (mul_assoc _ _ _).symm
            _ = ∑ p : (∀ t : Fin m, Fin (r ⟨t.val, by omega⟩)) × Fin (r jm),
                  ((∏ t : Fin m, a ⟨t.val, by omega⟩ (p.1 t) (x ⟨t.val, by omega⟩)) *
                    a jm p.2 (x tm)) * contractPrefix astar m (by omega) p.1 (b jm p.2) x :=
                  (Fintype.sum_prod_type
                    (fun p : (∀ t : Fin m, Fin (r ⟨t.val, by omega⟩)) × Fin (r jm) =>
                      ((∏ t : Fin m, a ⟨t.val, by omega⟩ (p.1 t) (x ⟨t.val, by omega⟩)) *
                        a jm p.2 (x tm)) *
                        contractPrefix astar m (by omega) p.1 (b jm p.2) x)).symm
            _ = ∑ ψ : ∀ t : Fin (m + 1), Fin (r ⟨t.val, by omega⟩),
                  (∏ t : Fin (m + 1), a ⟨t.val, by omega⟩ (ψ t) (x ⟨t.val, by omega⟩)) *
                    Bnext ψ x := by
                  rw [← Equiv.sum_comp e]
                  refine Finset.sum_congr rfl fun ψ _ => ?_
                  rw [Fin.prod_univ_castSucc]
                  rfl
    rcases hind (d - 1) le_rfl with ⟨B, hB_inv, hB_eq⟩
    let x₀ : ∀ j : Fin d, X j := fun j => Classical.choice (hne j)
    let tLast : Fin d := ⟨d - 1, by omega⟩
    let κ := ∀ t : Fin (d - 1), Fin (r t)
    let gTerm : κ → Tensor X F Finset.univ := fun φ x =>
      (∏ t : Fin (d - 1), a t (φ t) (x ⟨⟨t.val, by omega⟩, Finset.mem_univ _⟩)) *
        B φ (Function.update x₀ tLast (x ⟨tLast, Finset.mem_univ _⟩))
    have hT_eq : T = ∑ φ : κ, gTerm φ := by
      funext x
      rw [Finset.sum_apply]
      let x' : ∀ l : Fin d, X l := fun l => x ⟨l, Finset.mem_univ l⟩
      have hxeq : T x = T (fun l => x' l.1) := rfl
      rw [hxeq, hB_eq x']
      refine Finset.sum_congr rfl fun φ _ => ?_
      congr 1
      refine eq_of_update_lt_invariant (B φ) (d - 1) (hB_inv φ) x'
        (Function.update x₀ tLast (x' tLast)) fun t ht => ?_
      have hteq : t = tLast := Fin.ext (show t.val = d - 1 by omega)
      subst hteq
      simp
    have hterm_rank : ∀ φ : κ, HasRRankOne (R_tr Finset.univ) (gTerm φ) := by
      intro φ
      rw [hasRRankOne_def]
      refine ⟨⊥, mem_R_tr.mpr rfl, ?_⟩
      let f : ∀ j : Fin d, X j → F := fun j u =>
        if hj : j.val < d - 1 then a ⟨j.val, hj⟩ (φ ⟨j.val, hj⟩) u
        else B φ (Function.update x₀ tLast
          (cast (congrArg X (Fin.ext (show j.val = d - 1 by omega))) u))
      have hfeq : gTerm φ = fun x => ∏ j : Fin d, f j (x ⟨j, Finset.mem_univ j⟩) := by
        funext x
        rw [fin_prod_split_last (by omega) (fun j : Fin d => f j (x ⟨j, Finset.mem_univ j⟩))]
        dsimp only [gTerm]
        congr 1
        · refine Finset.prod_congr rfl fun t _ => ?_
          simp [f, t.is_lt]
        · simp [f, tLast]
      rw [hfeq]
      exact hasPartRankOne_bot_prod f
    have hrank_le : tensorRank T ≤ (Finset.univ : Finset κ).card := by
      rw [tensorRank_def, hT_eq]
      exact rRank_le_of_hasRRankLe (hasRRankLe_sum Finset.univ gTerm fun φ _ => hterm_rank φ)
    have hcard : (Finset.univ : Finset κ).card = ∏ t : Fin (d - 1), r t := by
      rw [Finset.card_univ, Fintype.card_pi]
      exact Finset.prod_congr rfl fun t _ => Fintype.card_fin (r t)
    rw [hcard] at hrank_le
    exact hrank_le.trans (Finset.prod_le_prod fun t _ => hr t)
  · push Not at hne
    rcases hne with ⟨j₀, hj₀⟩
    have hT0 : T = 0 := by
      funext x
      exact hj₀.elim (x ⟨j₀, Finset.mem_univ j₀⟩)
    rw [hT0, tensorRank_def, rRank_zero]
    exact Nat.zero_le _

end FlatteningRankExample

end

end Papers.arxiv_2310_11356
