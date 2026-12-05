module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Buratti, Anamari Nakic, "Additivity
   of symmetric and subspace designs", arXiv:2307.08134, https://arxiv.org/abs/2307.08134.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08134.Defs

import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Additivity of Cyclic Symmetric Designs (`arxiv-2307.08134`, Section 3)

Section 3 of Buratti and Nakić (*Additivity of symmetric and subspace designs*,
`arXiv:2307.08134`): `cyclicSymmetric_exists_differenceSet`, Theorem 3.1
(`theorem_cyclic_symmetric_additive`, `theorem_cyclic_symmetric_additive_galoisField`), Singer's
theorem (`pgBlocks_isCyclic`, `pgBlocks_pred_isCyclic`), Corollary 3.2
(`corollary_pg_pointHyperplane_additive`, `corollary_pg_plane_additive`), Paley Corollaries
3.4 & 3.5 (`corollary_paley_additive`, `corollary_mersenne_paley_almostStrictlyAdditive`), and
`paley_three_not_isAdditiveUnder` / `paley_three_not_additive_counterexample` (standard axioms).

## Source correspondence

- `main.tex` (`arXiv:2307.08134`, Section 3): L316–L320
  (`cyclicSymmetric_exists_differenceSet`), L330–L359 (`\label{wow}`,
  `theorem_cyclic_symmetric_additive`), L371–L382 (`pgBlocks_pred_isCyclic`,
  `corollary_pg_pointHyperplane_additive`, `corollary_pg_plane_additive`), L407–L425
  (`corollary_paley_additive`, `corollary_mersenne_paley_almostStrictlyAdditive`,
  `paley_three_not_additive_counterexample`).
-/

namespace Papers.arxiv_2307_08134

open scoped LinearAlgebra.Projectivization

public section

section CyclicSymmetricToDifferenceSet

private lemma symmetricBIBD_block_lt {V : Type*} [Fintype V] {v k l : ℕ}
    {B : Finset (Finset V)} (hB : B.IsSymmetricBIBD v k l) (hv : 2 ≤ v) : k < v := by
  refine lt_of_le_of_ne (hB.isBIBD.le_of_isTDesign hv).2 fun hkv ↦ ?_
  have eqU : ∀ {β : Finset V}, β ∈ B → β = Finset.univ := fun hβ ↦
    Finset.eq_univ_of_card _ (by rw [hB.isBIBD.card_block hβ, hkv, hB.isBIBD.card_ground])
  have hle1 : B.card ≤ 1 := Finset.card_le_one.mpr fun _ h₁ _ h₂ ↦ (eqU h₁).trans (eqU h₂).symm
  have hBv : B.card = v := hB.card_blocks; omega

private lemma addRight_perm_pow {v : ℕ} (m : ℕ) (p : ZMod v) :
    ((Equiv.addRight (1 : ZMod v)) ^ m) p = p + (m : ZMod v) := by
  induction m with | zero => simp | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.coe_addRight]; push_cast; ring

private lemma permMatrix_pow {n R : Type*} [DecidableEq n] [Fintype n] [Semiring R]
    (σ : Equiv.Perm n) (m : ℕ) : (σ ^ m).permMatrix R = (σ.permMatrix R) ^ m := by
  induction m with | zero => simp [pow_zero] | succ m ih =>
    rw [pow_succ', pow_succ, Matrix.permMatrix_mul, ih]

private lemma zmod_ne_zero_of_pos_val {v : ℕ} [NeZero v] {x : ZMod v} (hx : x ≠ 0) : 0 < x.val :=
  Nat.pos_of_ne_zero fun h ↦ hx (ZMod.val_injective v (h.trans ZMod.val_zero.symm))

/-- Up to isomorphism, every cyclic symmetric `(v, k, l)` design (`2 ≤ v`) is the development
`D.differenceSetDevelopment` of a `(v, k, l)`-difference set `D ⊆ ZMod v`. -/
theorem cyclicSymmetric_exists_differenceSet {V : Type*} [Fintype V] {v k l : ℕ}
    {B : Finset (Finset V)} (hB : B.IsSymmetricBIBD v k l) (hv : 2 ≤ v)
    (hcyc : IsCyclicDesign B) :
    let _ : NeZero v := ⟨by omega⟩
    ∃ (e : V ≃ ZMod v) (D : Finset (ZMod v)),
      D.IsDifferenceSet v k l ∧
        B.image (fun β ↦ β.map e.toEmbedding) = D.differenceSetDevelopment := by
  classical
  let _ : NeZero v := ⟨by omega⟩
  rcases isCyclicDesign_iff.mp hcyc with ⟨σ, ⟨x₀, hbij₀⟩, hσB⟩
  have hcardV : Fintype.card V = v := hB.isBIBD.card_ground
  let f₀ : ZMod v → V := fun i ↦ (σ ^ i.val) x₀
  have hinj₀ : Function.Injective f₀ := fun i j hij ↦ by
    have hi : ((i.val : ℕ) : ZMod (Fintype.card V)).val = i.val :=
      ZMod.val_natCast_of_lt ((ZMod.val_lt i).trans_eq hcardV.symm)
    have hj : ((j.val : ℕ) : ZMod (Fintype.card V)).val = j.val :=
      ZMod.val_natCast_of_lt ((ZMod.val_lt j).trans_eq hcardV.symm)
    have heq := congrArg ZMod.val (hbij₀.1 (a₁ := (i.val : ℕ)) (a₂ := (j.val : ℕ))
      (by simpa only [f₀, hi, hj] using hij))
    exact ZMod.val_injective v (by rwa [hi, hj] at heq)
  let e₀ : ZMod v ≃ V := Equiv.ofBijective f₀
    ((Fintype.bijective_iff_injective_and_card f₀).mpr ⟨hinj₀, by rw [ZMod.card, hcardV]⟩)
  have hpow_v : (σ ^ v) x₀ = x₀ := by
    obtain ⟨j, hj⟩ := e₀.surjective ((σ ^ v) x₀)
    by_cases hj0 : j = 0
    · simpa [e₀, f₀, hj0] using hj.symm
    · have hmul : (σ ^ j.val) ((σ ^ (v - j.val)) x₀) = (σ ^ j.val) x₀ := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (ZMod.val_lt j).le]
        exact hj.symm
      have hm : ((v - j.val : ℕ) : ZMod v).val = v - j.val :=
        ZMod.val_natCast_of_lt (Nat.sub_lt (by omega) (zmod_ne_zero_of_pos_val hj0))
      have h0 := congrArg ZMod.val (e₀.injective (show e₀ ((v - j.val : ℕ) : ZMod v) = e₀ 0 by
        simpa [e₀, f₀, hm] using (σ ^ j.val).injective hmul))
      rw [hm, ZMod.val_zero] at h0; have := ZMod.val_lt j; omega
  have hσ_e₀ : ∀ i : ZMod v, σ (e₀ i) = e₀ (i + 1) := fun i ↦ by
    change σ ((σ ^ i.val) x₀) = (σ ^ (i + 1).val) x₀
    rw [← Equiv.Perm.mul_apply, ← pow_succ']
    have hcast : i + 1 = ((i.val + 1 : ℕ) : ZMod v) := by simp [Nat.cast_add]
    rcases Nat.lt_or_eq_of_le (by have := ZMod.val_lt i; omega : i.val + 1 ≤ v) with hlt | heq
    · rw [hcast, ZMod.val_natCast_of_lt hlt]
    · rw [hcast, heq, ZMod.natCast_self, ZMod.val_zero, pow_zero, Equiv.Perm.one_apply, hpow_v]
  let e : V ≃ ZMod v := e₀.symm
  have he_shift : ∀ x : V, e (σ x) = e x + 1 := fun x ↦
    e₀.injective (by rw [Equiv.apply_symm_apply, ← hσ_e₀ (e x), Equiv.apply_symm_apply])
  let B' : Finset (Finset (ZMod v)) := B.image (fun β ↦ β.map e.toEmbedding)
  have hB' : B'.IsSymmetricBIBD v k l := (Equiv.isSymmetricBIBD_image_iff e).mpr hB
  have hshift1 : ∀ β ∈ B', β.image (· + 1) ∈ B' := fun β hβ ↦ by
    rcases Finset.mem_image.mp hβ with ⟨γ, hγ, rfl⟩
    refine Finset.mem_image.mpr ⟨γ.image σ, hσB γ hγ, ?_⟩
    ext z; simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨x, ⟨y, hy, hyx⟩, hxz⟩ ↦ ⟨e y, ⟨y, hy, rfl⟩, by rw [← he_shift, hyx, hxz]⟩,
      fun ⟨w, ⟨y, hy, hyw⟩, hwz⟩ ↦ ⟨σ y, ⟨y, hy, rfl⟩, by rw [he_shift, hyw, hwz]⟩⟩
  let σB : ZMod v ≃ B' :=
    Fintype.equivOfCardEq (by rw [ZMod.card, Fintype.card_coe, hB'.card_blocks])
  let _ : Configuration.IsBlockDesign (ZMod v) B' k l := hB'.isBIBD.configurationIsBlockDesign
  let N : Matrix (ZMod v) (ZMod v) ℚ :=
    Matrix.of fun p q ↦ Configuration.incidenceMatrix ℚ (ZMod v) B' p (σB q)
  have hN_unit : IsUnit N :=
    (Configuration.IsBlockDesign.isUnit_and_commute_incidenceMatrix_submatrix (P := ZMod v)
      (L := B') (k := k) (m := l) (by rw [ZMod.card]; exact hv)
      (by rw [ZMod.card]; exact symmetricBIBD_block_lt hB' hv) hB'.isBIBD.pos σB).1
  let P_V : Equiv.Perm (ZMod v) := Equiv.addRight (1 : ZMod v)
  let P_B : Equiv.Perm B' := Equiv.ofBijective
    (fun β : B' ↦ ⟨β.1.image (· + 1), hshift1 β.1 β.2⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ heq ↦ Subtype.ext
      (Finset.image_injective (add_left_injective (1 : ZMod v)) (congrArg Subtype.val heq)), rfl⟩)
  have hPB_val : ∀ β : B', (P_B β).1 = β.1.image (· + 1) := fun _ ↦ rfl
  let π : Equiv.Perm (ZMod v) := σB.trans (P_B.trans σB.symm)
  have hσB_π : ∀ q : ZMod v, σB (π q) = P_B (σB q) := fun q ↦ by simp [π]
  let Q₁ : Matrix (ZMod v) (ZMod v) ℚ := P_V.permMatrix ℚ
  let Q₂ : Matrix (ZMod v) (ZMod v) ℚ := π.permMatrix ℚ
  have hconj : Q₁ * N = N * Q₂ := by
    rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]; ext p q
    simp only [Matrix.submatrix_apply, id_eq, N, Matrix.of_apply,
      Configuration.incidenceMatrix_apply]
    have hmem : P_V p ∈ σB q ↔ p ∈ σB (π.symm q) := by
      have hq : (σB q).1 = (P_B (σB (π.symm q))).1 := by
        rw [← hσB_π (π.symm q), π.apply_symm_apply]
      simp only [Finset.mem_blockSubtype_iff, hq, hPB_val, P_V, Equiv.coe_addRight,
        Finset.mem_image]
      exact ⟨fun ⟨a, ha, ha1⟩ ↦ (add_left_injective (1 : ZMod v) ha1) ▸ ha,
        fun hp ↦ ⟨p, hp, rfl⟩⟩
    simp [hmem]
  have hπ_nofix : ∀ m : ℕ, 0 < m → m < v → ∀ q : ZMod v, (π ^ m) q ≠ q := by
    intro m hm0 hmv q hfix
    have hpow_conj : N * Q₂ ^ m = Q₁ ^ m * N := (SemiconjBy.pow_right hconj.symm m).eq
    obtain ⟨U, hU⟩ := hN_unit
    have htrace_eq : Matrix.trace (Q₂ ^ m) = Matrix.trace (Q₁ ^ m) := by
      rw [show Q₂ ^ m = (↑U⁻¹ : Matrix (ZMod v) (ZMod v) ℚ) * Q₁ ^ m * (↑U : Matrix _ _ ℚ) by
        rw [Matrix.mul_assoc, hU, ← hpow_conj, ← hU, ← Matrix.mul_assoc, ← Units.val_mul,
          inv_mul_cancel, Units.val_one, Matrix.one_mul], Matrix.trace_units_conj']
    rw [← permMatrix_pow, ← permMatrix_pow, Matrix.trace_permutation,
      Matrix.trace_permutation] at htrace_eq
    have hPV_empty : Function.fixedPoints (P_V ^ m) = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun p hp ↦ by
        rw [Function.mem_fixedPoints_iff, addRight_perm_pow, add_eq_left] at hp
        have hm0' := congrArg ZMod.val hp
        rw [ZMod.val_natCast_of_lt hmv, ZMod.val_zero] at hm0'; omega
    rw [hPV_empty, Set.ncard_empty, Nat.cast_zero, Nat.cast_eq_zero] at htrace_eq
    exact Set.eq_empty_iff_forall_notMem.mp
      ((Set.ncard_eq_zero (Set.toFinite _)).mp htrace_eq) q hfix
  rcases Finset.card_pos.mp (by rw [hB'.card_blocks]; omega) with ⟨D, hD⟩
  have hPB_pow : ∀ (m : ℕ) (β : B'), ((P_B ^ m) β).1 = β.1.image (· + (m : ZMod v)) := fun m ↦ by
    induction m with | zero => intro β; simp | succ m ih =>
      intro β; rw [pow_succ', Equiv.Perm.mul_apply, hPB_val, ih, Finset.image_image]
      congr 1; ext x; simp only [Function.comp_apply]; push_cast; ring
  have hshift : ∀ g : ZMod v, ∀ β ∈ B', β.image (· + g) ∈ B' := fun g β hβ ↦ by
    rw [← ZMod.natCast_zmod_val g, ← hPB_pow g.val ⟨β, hβ⟩]; exact ((P_B ^ g.val) ⟨β, hβ⟩).2
  have hσB_π_pow : ∀ (m : ℕ) (q : ZMod v), σB ((π ^ m) q) = (P_B ^ m) (σB q) := fun m ↦ by
    induction m with | zero => intro q; simp | succ m ih =>
      intro q
      rw [pow_succ', Equiv.Perm.mul_apply, hσB_π, ih, ← Equiv.Perm.mul_apply, ← pow_succ']
  have hinj_trans : Function.Injective (fun g : ZMod v ↦ D.image (· + g)) :=
    fun g₁ g₂ heq ↦ by
      by_contra hne
      have hD_fix : D.image (· + (g₂ - g₁)) = D := by
        have h1 : D.image (· + (g₂ - g₁)) = (D.image (· + g₂)).image (· + (-g₁)) := by
          rw [Finset.image_image]; congr 1; ext x; simp only [Function.comp_apply]; ring
        dsimp only at heq; rw [h1, ← heq, Finset.image_image]; simp
      have hq_fix : (π ^ (g₂ - g₁).val) (σB.symm ⟨D, hD⟩) = σB.symm ⟨D, hD⟩ := by
        apply σB.injective; rw [hσB_π_pow, Equiv.apply_symm_apply]
        exact Subtype.ext (by rw [hPB_pow, ZMod.natCast_zmod_val]; exact hD_fix)
      exact hπ_nofix (g₂ - g₁).val (zmod_ne_zero_of_pos_val (sub_ne_zero.mpr (Ne.symm hne)))
        (ZMod.val_lt _) _ hq_fix
  have hB'_eq : B' = D.differenceSetDevelopment := by
    refine (Finset.eq_of_subset_of_card_le (fun β hβ ↦ ?_) ?_).symm
    · rcases Finset.mem_differenceSetDevelopment_iff.mp hβ with ⟨g, rfl⟩; exact hshift g D hD
    · rw [Finset.differenceSetDevelopment_def, Finset.card_image_of_injective _ hinj_trans,
        Finset.card_univ, ZMod.card, hB'.card_blocks]
  refine ⟨e, D, Finset.isDifferenceSet_iff.mpr ⟨ZMod.card v, hB'.isBIBD.card_block hD,
    fun d hd ↦ ?_⟩, hB'_eq⟩
  have hcard_bij : ((D ×ˢ D).filter fun p ↦ p.1 - p.2 = d).card =
      (B'.filter ({0, d} ⊆ ·)).card := by
    refine Finset.card_bij (fun p _ ↦ D.image (· + (-p.2))) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp; rw [Finset.mem_filter, Finset.mem_product] at hp
      refine Finset.mem_filter.mpr ⟨hshift (-b) D hD, fun z hz ↦ ?_⟩
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Finset.mem_image.mpr ⟨b, hp.1.2, by ring⟩
      · rw [Finset.mem_singleton.mp hz']
        exact Finset.mem_image.mpr ⟨a, hp.1.1, by rw [← hp.2]; ring⟩
    · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq; rw [Finset.mem_filter] at hp₁ hp₂
      have hb_eq : b₁ = b₂ := neg_injective (hinj_trans heq)
      exact Prod.ext (sub_left_injective (hb_eq ▸ hp₁.2.trans hp₂.2.symm)) hb_eq
    · intro β hβ; rw [Finset.mem_filter, hB'_eq, Finset.mem_differenceSetDevelopment_iff] at hβ
      rcases hβ with ⟨⟨g, rfl⟩, hsub⟩
      rcases Finset.mem_image.mp (hsub (Finset.mem_insert_self 0 {d})) with ⟨b, hb, hbg⟩
      rcases Finset.mem_image.mp (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self d)))
        with ⟨a, ha, hag⟩
      have hg_neg : g = -b := eq_neg_of_add_eq_zero_right hbg
      exact ⟨(a, b), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨ha, hb⟩, by rw [← hag, hg_neg]; ring⟩, by rw [hg_neg]⟩
  rw [hcard_bij]; exact hB'.isBIBD.card_filter_subset_eq (Finset.card_pair hd.symm)

end CyclicSymmetricToDifferenceSet

section CyclicSymmetricAdditiveTheorem

private lemma pow_val_injective {v : ℕ} [NeZero v] {F : Type*} [Field F] {u : Fˣ}
    (hu : orderOf u = v) :
    Function.Injective (fun x : ZMod v ↦ ((u ^ x.val : Fˣ) : F)) := by
  intro x y hxy; have hunit : u ^ x.val = u ^ y.val := Units.ext hxy
  wlog hle : x.val ≤ y.val generalizing x y
  · exact (this hxy.symm hunit.symm (le_of_not_ge hle)).symm
  have hdvd : v ∣ y.val - x.val := by
    have h := orderOf_dvd_iff_pow_eq_one.mpr (mul_left_cancel
      (by rw [← pow_add, Nat.add_sub_of_le hle, mul_one, hunit] :
        u ^ x.val * u ^ (y.val - x.val) = u ^ x.val * 1))
    rwa [hu] at h
  have h0 := Nat.eq_zero_of_dvd_of_lt hdvd (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt y))
  exact ZMod.val_injective v (by omega)

private lemma pow_val_add {v : ℕ} [NeZero v] {F : Type*} [Field F] {u : Fˣ}
    (hu : orderOf u = v) (a b : ZMod v) :
    ((u ^ (a + b).val : Fˣ) : F) = ((u ^ a.val : Fˣ) : F) * ((u ^ b.val : Fˣ) : F) := by
  have hmod : u ^ ((a.val + b.val) % v) = u ^ (a.val + b.val) := by
    have h := pow_mod_orderOf u (a.val + b.val); rwa [hu] at h
  simpa only [Units.val_mul] using
    congrArg Units.val (by rw [ZMod.val_add, hmod, pow_add] : u ^ (a + b).val = _ * _)

private lemma orderOf_zmod_pos {v : ℕ} [NeZero v] {p : ℕ} (hcop : Nat.Coprime p v) :
    0 < orderOf (p : ZMod v) := by
  rw [← ZMod.coe_unitOfCoprime p hcop, orderOf_units]; exact orderOf_pos _

/-- If `B` is a cyclic symmetric `(v, k, l)` design (`2 ≤ v`) and `p` is a prime dividing `k - l`
and not `v`, then `B` is additive under the additive group of
`GaloisField p (orderOf (p : ZMod v))`. -/
theorem theorem_cyclic_symmetric_additive_galoisField {V : Type*} [Fintype V] {v k l p : ℕ}
    {B : Finset (Finset V)} (hB : B.IsSymmetricBIBD v k l) (hv : 2 ≤ v)
    (hcyc : IsCyclicDesign B) [Fact p.Prime] (hdvd : p ∣ k - l) (hndvd : ¬ p ∣ v) :
    IsAdditiveUnder (GaloisField p (orderOf (p : ZMod v))) B := by
  classical
  let _ : NeZero v := ⟨by omega⟩
  obtain ⟨e, D, hD, hB'⟩ := cyclicSymmetric_exists_differenceSet hB hv hcyc
  rw [← Equiv.isAdditiveUnder_image_iff e, hB']
  have hp : p.Prime := Fact.out
  let t : ℕ := orderOf (p : ZMod v)
  have ht_pos : 0 < t := orderOf_zmod_pos (hp.coprime_iff_not_dvd.mpr hndvd)
  have hv_dvd_pt : v ∣ p ^ t - 1 := (ZMod.natCast_eq_zero_iff (p ^ t - 1) v).mp (by
    rw [Nat.cast_sub (Nat.one_le_pow t p hp.pos), Nat.cast_pow, Nat.cast_one,
      pow_orderOf_eq_one, sub_self])
  let F := GaloisField p t; let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hζ_ord : orderOf ζ = p ^ t - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hζ, Nat.card_eq_fintype_card, Fintype.card_units,
      ← Nat.card_eq_fintype_card, GaloisField.card p t ht_pos.ne']
  let m : ℕ := (p ^ t - 1) / v
  have hvm : v * m = p ^ t - 1 := Nat.mul_div_cancel' hv_dvd_pt
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by
    have hpt := Nat.one_lt_pow ht_pos.ne' hp.one_lt; rw [hm0, mul_zero] at hvm; omega
  let g : Fˣ := ζ ^ m
  have hg_ord : orderOf g = v := by
    rw [show g = ζ ^ m from rfl, orderOf_pow, hζ_ord, ← hvm,
      Nat.gcd_eq_right (dvd_mul_left m v), Nat.mul_div_cancel v hm_pos]
  let fPos : ZMod v → F := fun x ↦ ((g ^ x.val : Fˣ) : F)
  let fNeg : ZMod v → F := fun x ↦ ((g⁻¹ ^ x.val : Fˣ) : F)
  have hf_sub : ∀ a b : ZMod v, fPos a * fNeg b = fPos (a - b) := fun a b ↦ by
    have hinv : fNeg b * fPos b = 1 := by
      dsimp only [fNeg, fPos]
      rw [← Units.val_mul, ← mul_pow, inv_mul_cancel, one_pow, Units.val_one]
    rw [show fPos a = fPos (a - b) * fPos b by rw [← pow_val_add hg_ord, sub_add_cancel],
      mul_assoc, mul_comm (fPos b), hinv, mul_one]
  have hfPos_zero : fPos 0 = 1 := by simp [fPos]
  have hS_zero : ∑ x : ZMod v, fPos x = 0 := by
    let S : F := ∑ x : ZMod v, fPos x
    have hmul : fPos 1 * S = S := by
      rw [Finset.mul_sum]; refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans
        (Equiv.sum_comp (Equiv.addRight (1 : ZMod v)) fPos)
      rw [← pow_val_add hg_ord 1 x, add_comm 1 x]; rfl
    have h1_ne : (1 : ZMod v) ≠ 0 := fun h0 ↦ by
      have hval := congrArg ZMod.val h0
      rw [ZMod.val_zero, ← Nat.cast_one, ZMod.val_natCast_of_lt (by omega : 1 < v)] at hval
      omega
    exact (mul_eq_zero.mp (by rw [sub_mul, one_mul, hmul, sub_self])).resolve_left
      (sub_ne_zero.mpr fun h1 ↦ h1_ne (pow_val_injective hg_ord (h1.trans hfPos_zero.symm)))
  let σPos : F := ∑ d ∈ D, fPos d; let σNeg : F := ∑ d ∈ D, fNeg d
  have hprod : σPos * σNeg = ((k : F) - (l : F)) + (l : F) * ∑ x : ZMod v, fPos x := by
    have hfib : σPos * σNeg = ∑ d ∈ (Finset.univ : Finset (ZMod v)),
        ∑ p ∈ (D ×ˢ D).filter (fun p ↦ p.1 - p.2 = d), fPos (p.1 - p.2) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product',
        Finset.sum_congr rfl (fun (p : ZMod v × ZMod v) _ ↦ hf_sub p.1 p.2)]
      exact (Finset.sum_fiberwise_of_maps_to (s := D ×ˢ D) (t := (Finset.univ : Finset (ZMod v)))
        (g := fun p ↦ p.1 - p.2) (fun _ _ ↦ Finset.mem_univ _) _).symm
    have h0 : ∑ p ∈ (D ×ˢ D).filter (fun p ↦ p.1 - p.2 = 0), fPos (p.1 - p.2) = (k : F) := by
      have hbij : ∑ p ∈ (D ×ˢ D).filter (fun p ↦ p.1 - p.2 = 0), fPos (p.1 - p.2) =
          ∑ _d ∈ D, (1 : F) := Finset.sum_bij (fun p _ ↦ p.1)
        (fun _ hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
        (fun _ h₁ _ h₂ heq ↦ Prod.ext heq ((sub_eq_zero.mp (Finset.mem_filter.mp h₁).2).symm.trans
          (heq.trans (sub_eq_zero.mp (Finset.mem_filter.mp h₂).2))))
        (fun d hd ↦ ⟨(d, d), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hd, hd⟩, sub_self d⟩, rfl⟩)
        (fun _ hp ↦ by rw [(Finset.mem_filter.mp hp).2, hfPos_zero])
      rw [hbij, Finset.sum_const, nsmul_one, hD.card]
    have herase : ∑ d ∈ (Finset.univ : Finset (ZMod v)).erase 0,
          ∑ p ∈ (D ×ˢ D).filter (fun p ↦ p.1 - p.2 = d), fPos (p.1 - p.2) =
        ∑ d ∈ (Finset.univ : Finset (ZMod v)).erase 0, (l : F) * fPos d :=
      Finset.sum_congr rfl fun d hd ↦ by
        rw [Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2],
          Finset.sum_const, nsmul_eq_mul, hD.card_filter_sub_eq (Finset.mem_erase.mp hd).1]
    rw [hfib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0), h0, herase,
      ← Finset.mul_sum, ← Finset.add_sum_erase Finset.univ fPos (Finset.mem_univ 0),
      hfPos_zero]; ring
  have hlk : l ≤ k := by
    have hkv := symmetricBIBD_block_lt hB hv; have hk2 := (hB.isBIBD.le_of_isTDesign hv).1
    have hrel := hD.mul_sub_one_eq; by_contra! hlt
    have := Nat.mul_le_mul_left k (by omega : k - 1 ≤ v - 1)
    have := Nat.mul_lt_mul_of_pos_right hlt (by omega : 0 < v - 1); omega
  have hkl_zero : ((k : F) - (l : F)) = 0 := by
    rw [← Nat.cast_sub hlk]; exact (CharP.cast_eq_zero_iff F p (k - l)).mpr hdvd
  have hbranch : ∀ u : Fˣ, orderOf u = v →
      (∑ d ∈ D, ((u ^ d.val : Fˣ) : F)) = 0 → IsAdditiveUnder F D.differenceSetDevelopment :=
    fun u hu hsum0 ↦ (isAdditiveUnder_iff F).mpr
      ⟨fun x ↦ ((u ^ x.val : Fˣ) : F), pow_val_injective hu, fun β hβ ↦ by
        rcases Finset.mem_differenceSetDevelopment_iff.mp hβ with ⟨g, rfl⟩
        rw [Finset.sum_image (fun _ _ _ _ h ↦ add_left_injective g h),
          Finset.sum_congr rfl fun d _ ↦ pow_val_add hu d g, ← Finset.sum_mul, hsum0, zero_mul]⟩
  exact (mul_eq_zero.mp (by rw [hprod, hS_zero, hkl_zero, mul_zero, add_zero] :
    σPos * σNeg = 0)).elim (hbranch g hg_ord) (hbranch g⁻¹ (by rw [orderOf_inv, hg_ord]))

/-- Every cyclic symmetric `(v, k, l)` design with `2 ≤ v` and a prime `p` dividing `k - l` and
not `v` is `EA(p ^ t)`-additive under `Fin t → ZMod p`, where `t = orderOf (p : ZMod v)`. -/
theorem theorem_cyclic_symmetric_additive {V : Type*} [Fintype V] {v k l p : ℕ}
    {B : Finset (Finset V)} (hB : B.IsSymmetricBIBD v k l) (hv : 2 ≤ v)
    (hcyc : IsCyclicDesign B) [Fact p.Prime] (hdvd : p ∣ k - l) (hndvd : ¬ p ∣ v) :
    IsAdditiveUnder (Fin (orderOf (p : ZMod v)) → ZMod p) B := by
  let _ : NeZero v := ⟨by omega⟩
  exact (theorem_cyclic_symmetric_additive_galoisField hB hv hcyc hdvd hndvd).of_addEquiv
    (galoisFieldAddEquivPiZMod p (orderOf (p : ZMod v))
      (orderOf_zmod_pos ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hndvd)).ne')

/-- Under the cyclic symmetric design hypotheses, `B` is `G`-additive for any finite group `G`
satisfying `IsElementaryAbelianAddGroup p (orderOf (p : ZMod v)) G`. -/
theorem theorem_cyclic_symmetric_additive_of_isElementaryAbelian {V G : Type*} [Fintype V]
    [AddCommGroup G] [Finite G] {v k l p : ℕ} {B : Finset (Finset V)}
    (hB : B.IsSymmetricBIBD v k l) (hv : 2 ≤ v) (hcyc : IsCyclicDesign B) [Fact p.Prime]
    (hdvd : p ∣ k - l) (hndvd : ¬ p ∣ v)
    (hG : IsElementaryAbelianAddGroup p (orderOf (p : ZMod v)) G) :
    IsAdditiveUnder G B := by
  obtain ⟨e⟩ := nonempty_addEquiv_pi_zmod_of_isElementaryAbelian G hG
  exact (theorem_cyclic_symmetric_additive hB hv hcyc hdvd hndvd).of_addEquiv e.symm

end CyclicSymmetricAdditiveTheorem

section SingerAndProjectiveCorollary

private def projEquivOfLinearEquiv {K V W : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (e : V ≃ₗ[K] W) : ℙ K V ≃ ℙ K W where
  toFun := Projectivization.map e.toLinearMap e.injective
  invFun := Projectivization.map e.symm.toLinearMap e.symm.injective
  left_inv x := by
    induction x using Projectivization.ind with | h _ _ => simp [Projectivization.map_mk]
  right_inv y := by
    induction y using Projectivization.ind with | h _ _ => simp [Projectivization.map_mk]

private lemma pgBlocks_map_linearEquiv {K V W : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [DecidableEq (ℙ K W)] (e : V ≃ₗ[K] W) (d : ℕ) :
    (pgBlocks K V d).image (fun β ↦ β.map (projEquivOfLinearEquiv e).toEmbedding) =
      pgBlocks K W d := by
  classical
  ext γ; simp only [Finset.mem_image, mem_pgBlocks_iff]; constructor
  · rintro ⟨β, ⟨L, hdim, rfl⟩, rfl⟩
    refine ⟨Projectivization.Subspace.map e.toLinearMap e.injective L,
      by rw [Projectivization.Subspace.submodule_map, e.finrank_map_eq, hdim], ?_⟩
    ext p; simp only [mem_subspaceFinset_iff, Projectivization.Subspace.mem_map_iff,
      Finset.mem_map, Equiv.coe_toEmbedding]; rfl
  · rintro ⟨M, hdim, rfl⟩
    let L := Projectivization.Subspace.map e.symm.toLinearMap e.symm.injective M
    refine ⟨subspaceFinset L, ⟨L,
      by rw [Projectivization.Subspace.submodule_map, e.symm.finrank_map_eq, hdim], rfl⟩, ?_⟩
    ext p; simp only [Finset.mem_map, Equiv.coe_toEmbedding, mem_subspaceFinset_iff, L,
      Projectivization.Subspace.mem_map_iff]
    refine ⟨fun ⟨q, ⟨r, hr, hqr⟩, hqp⟩ ↦ ?_, fun hp ↦ ⟨(projEquivOfLinearEquiv e).symm p,
      ⟨p, hp, rfl⟩, (projEquivOfLinearEquiv e).apply_symm_apply p⟩⟩
    rw [← hqp, ← hqr]
    change (projEquivOfLinearEquiv e) ((projEquivOfLinearEquiv e).symm r) ∈ M
    rwa [(projEquivOfLinearEquiv e).apply_symm_apply r]

private lemma equiv_isCyclicDesign_image {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    (e : V ≃ W) {B : Finset (Finset V)}
    (hcyc : IsCyclicDesign (B.image fun β ↦ β.map e.toEmbedding)) :
    IsCyclicDesign B := by
  classical
  rcases isCyclicDesign_iff.mp hcyc with ⟨τ, ⟨y₀, hbij⟩, hτ⟩
  let σ : Equiv.Perm V := e.trans (τ.trans e.symm)
  have hσ_pow : ∀ (m : ℕ) (x : V), (σ ^ m) x = e.symm ((τ ^ m) (e x)) := fun m ↦ by
    induction m with | zero => intro x; simp | succ m ih =>
      intro x; rw [pow_succ', Equiv.Perm.mul_apply, ih]; simp [σ, pow_succ']
  have hcardVW : Fintype.card V = Fintype.card W := Fintype.card_congr e
  refine isCyclicDesign_iff.mpr ⟨σ, ⟨e.symm y₀, ?_⟩, fun β hβ ↦ ?_⟩
  · by_cases hV0 : Fintype.card V = 0
    · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV0
      exact ⟨fun _ ↦ this.elim (e.symm y₀), fun x ↦ this.elim x⟩
    · let _ : NeZero (Fintype.card V) := ⟨hV0⟩
      let _ : NeZero (Fintype.card W) := ⟨hcardVW ▸ hV0⟩
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij ↦ ?_, by simp⟩
      have hij' : (τ ^ i.val) y₀ = (τ ^ j.val) y₀ := by simpa [hσ_pow] using congrArg e hij
      have hi' : ((i.val : ℕ) : ZMod (Fintype.card W)).val = i.val :=
        ZMod.val_natCast_of_lt ((ZMod.val_lt i).trans_eq hcardVW)
      have hj' : ((j.val : ℕ) : ZMod (Fintype.card W)).val = j.val :=
        ZMod.val_natCast_of_lt ((ZMod.val_lt j).trans_eq hcardVW)
      have heq := congrArg ZMod.val (hbij.1 (a₁ := (i.val : ℕ)) (a₂ := (j.val : ℕ))
        (by simpa only [hi', hj'] using hij'))
      exact ZMod.val_injective _ (by rwa [hi', hj'] at heq)
  · rcases Finset.mem_image.mp (hτ _ (Finset.mem_image_of_mem _ hβ)) with ⟨γ, hγ, hγeq⟩
    have heq : ∀ s : Finset V, s.map e.toEmbedding = s.image e := fun s ↦ by
      ext y; simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_image]
    have himg : (β.image σ).image e = γ.image e := by
      rw [Finset.image_image, show (e ∘ σ) = (τ ∘ e) from funext fun x ↦ by simp [σ],
        ← Finset.image_image, ← heq β, ← hγeq, heq γ]
    exact Finset.image_injective e.injective himg ▸ hγ

/-- Singer's cyclic theorem for projective spaces: for any `(n + 1)`-dimensional vector space `W`
over a finite field `K` and any `d : ℕ`, `pgBlocks K W d` is a cyclic design. -/
theorem pgBlocks_isCyclic {K W : Type*} [Field K] [Fintype K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] {n : ℕ} (hW : Module.finrank K W = n + 1) (d : ℕ) :
    ∀ [Fintype (ℙ K W)], IsCyclicDesign (pgBlocks K W d) := by
  intro _
  classical
  obtain ⟨p, _⟩ := CharP.exists K; have _ : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  let _ : NeZero (n + 1) := ⟨Nat.succ_ne_zero n⟩; let L := FiniteField.Extension K p (n + 1)
  let _ : Fintype L := Fintype.ofFinite L; let _ : Fintype (ℙ K L) := Fintype.ofFinite (ℙ K L)
  let eWL : W ≃ₗ[K] L :=
    LinearEquiv.ofFinrankEq W L (hW.trans (FiniteField.finrank_extension K p (n + 1)).symm)
  refine equiv_isCyclicDesign_image (projEquivOfLinearEquiv eWL) ?_
  rw [pgBlocks_map_linearEquiv eWL d]
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := Lˣ)
  have hζ_ord : orderOf ζ = Fintype.card K ^ (n + 1) - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hζ, Nat.card_eq_fintype_card, Fintype.card_units,
      ← Nat.card_eq_fintype_card, FiniteField.natCard_extension, Nat.card_eq_fintype_card]
  let mulζ : L ≃ₗ[K] L :=
    { toFun := ((ζ : L) * ·), invFun := ((ζ⁻¹ : L) * ·), left_inv := fun _ ↦ by simp,
      right_inv := fun _ ↦ by simp, map_add' := mul_add _,
      map_smul' := fun c x ↦ by simp only [Algebra.smul_def, RingHom.id_apply]; ring }
  let σL : Equiv.Perm (ℙ K L) := projEquivOfLinearEquiv mulζ
  have hσL_pow : ∀ m : ℕ, (σL ^ m) (Projectivization.mk K (1 : L) one_ne_zero) =
      Projectivization.mk K ((ζ ^ m : Lˣ) : L) (ζ ^ m).ne_zero := fun m ↦ by
    induction m with | zero => simp | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      simp only [σL, projEquivOfLinearEquiv, Equiv.coe_fn_mk, Projectivization.map_mk]
      congr 1; simp [mulζ, pow_succ']
  let v : ℕ := Fintype.card (ℙ K L)
  have hv_eq : v = qBinom (Fintype.card K) (n + 1) 1 :=
    card_projectivization_eq_qBinom (FiniteField.finrank_extension K p (n + 1))
  let _ : NeZero v := ⟨(hv_eq ▸ Nat.qBinom_pos (Fintype.card K) (by omega)).ne'⟩
  refine isCyclicDesign_iff.mpr
    ⟨σL, ⟨Projectivization.mk K (1 : L) one_ne_zero, ?_⟩, fun β hβ ↦ ?_⟩
  · refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij ↦ ?_, by simp⟩
    wlog hle : i.val ≤ j.val generalizing i j
    · exact (this j i hij.symm (le_of_not_ge hle)).symm
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp (by
      simpa only [hσL_pow] using hij :
        Projectivization.mk K ((ζ ^ i.val : Lˣ) : L) _ =
          Projectivization.mk K ((ζ ^ j.val : Lˣ) : L) _)
    have hc' : ((ζ ^ j.val : Lˣ) : L) = (c⁻¹ : Kˣ) • ((ζ ^ i.val : Lˣ) : L) := by
      rw [← hc, inv_smul_smul]
    have hpow_eq : ((ζ ^ (j.val - i.val) : Lˣ) : L) = algebraMap K L ((c⁻¹ : Kˣ) : K) :=
      mul_left_cancel₀ (ζ ^ i.val).ne_zero (by
        rw [← Units.val_mul, ← pow_add, Nat.add_sub_of_le hle, hc', Units.smul_def,
          Algebra.smul_def, mul_comm])
    have hζ_pow : ζ ^ ((j.val - i.val) * (Fintype.card K - 1)) = 1 := Units.ext (by
      rw [pow_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
        ← Units.val_pow_eq_pow_val ζ (j.val - i.val), hpow_eq, ← map_pow,
        FiniteField.pow_card_sub_one_eq_one ((c⁻¹ : Kˣ) : K) (c⁻¹).ne_zero, map_one,
        Units.val_one])
    have hdvd := orderOf_dvd_iff_pow_eq_one.mpr hζ_pow
    rw [hζ_ord, ← qBinom_one_right_mul_sub_one, ← hv_eq] at hdvd
    have hv_dvd := Nat.dvd_of_mul_dvd_mul_right (Nat.sub_pos_of_lt Fintype.one_lt_card) hdvd
    have := Nat.eq_zero_of_dvd_of_lt hv_dvd (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt j))
    exact ZMod.val_injective v (by omega)
  · rw [show β.image σL = β.map (projEquivOfLinearEquiv mulζ).toEmbedding by
      ext x; simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding]; rfl]
    exact pgBlocks_map_linearEquiv mulζ d ▸ Finset.mem_image_of_mem _ hβ

/-- Singer's cyclic theorem specialized to the point-hyperplane design `pgBlocks K W (n - 1)`. -/
theorem pgBlocks_pred_isCyclic {K W : Type*} [Field K] [Fintype K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] {n : ℕ} (hW : Module.finrank K W = n + 1) :
    ∀ [Fintype (ℙ K W)], IsCyclicDesign (pgBlocks K W (n - 1)) :=
  pgBlocks_isCyclic hW (n - 1)

private lemma prime_not_dvd_qBinom {p q n : ℕ} (hp : p.Prime) (hpq : p ∣ q) :
    ¬ p ∣ qBinom q (n + 1) 1 := by
  have hv_split : qBinom q (n + 1) 1 = q * qBinom q n 1 + 1 := by
    rw [qBinom_one_right, Finset.sum_range_succ', qBinom_one_right, Finset.mul_sum, pow_zero]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ pow_succ' q i
  intro hdvd
  have h1 := Nat.dvd_sub hdvd (dvd_mul_of_dvd_left hpq (qBinom q n 1))
  rw [hv_split, Nat.add_sub_cancel_left] at h1; exact hp.not_dvd_one h1

/-- Multiplicative order `orderOf (p : ZMod (qBinom (p ^ α) (n + 1) 1)) = α * (n + 1)` for `p`
prime, `1 ≤ α`, and `2 ≤ n`. -/
theorem orderOf_prime_zmod_qBinom_eq {p α n : ℕ} [Fact p.Prime] (hα : 1 ≤ α) (hn : 2 ≤ n) :
    orderOf (p : ZMod (qBinom (p ^ α) (n + 1) 1)) = α * (n + 1) := by
  have hp : p.Prime := Fact.out
  let q : ℕ := p ^ α; let v : ℕ := qBinom q (n + 1) 1
  have hq : 2 ≤ q := hp.two_le.trans (le_self_pow₀ hp.pos (by omega))
  let _ : NeZero v := ⟨(Nat.qBinom_pos q (by omega)).ne'⟩
  have hv_mul : v * (q - 1) = q ^ (n + 1) - 1 := qBinom_one_right_mul_sub_one q (n + 1)
  have hp_pow : (p : ZMod v) ^ (α * (n + 1)) = 1 := by
    have h1 : 1 ≤ q ^ (n + 1) := Nat.one_le_pow (n + 1) q (by omega)
    simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
      zero_add, Nat.cast_one] using congrArg ((↑) : ℕ → ZMod v)
        (by rw [pow_mul, show q ^ (n + 1) = v * (q - 1) + 1 by omega] :
          p ^ (α * (n + 1)) = v * (q - 1) + 1)
  have hp_ndvd : ¬ p ∣ v := prime_not_dvd_qBinom hp (dvd_pow_self p (by omega))
  let t : ℕ := orderOf (p : ZMod v)
  have ht_pos : 0 < t := orderOf_zmod_pos (hp.coprime_iff_not_dvd.mpr hp_ndvd)
  have ht_dvd : t ∣ α * (n + 1) := orderOf_dvd_iff_pow_eq_one.mpr hp_pow
  refine le_antisymm (Nat.le_of_dvd (by positivity) ht_dvd) ?_
  by_contra! hlt; change t < α * (n + 1) at hlt; rcases ht_dvd with ⟨c, hc⟩
  have hc_ge2 : 2 ≤ c := by by_contra! hc1; interval_cases c <;> simp_all
  have ht_le : t ≤ α * n := by
    have h2t : 2 * t ≤ α * (2 * n) := (mul_comm 2 t).le.trans
      ((Nat.mul_le_mul_left t hc_ge2).trans (hc.symm.trans_le (Nat.mul_le_mul_left α (by omega))))
    rw [show α * (2 * n) = 2 * (α * n) by ring] at h2t; omega
  have hpt_dvd : v ∣ p ^ t - 1 := (ZMod.natCast_eq_zero_iff (p ^ t - 1) v).mp (by
    rw [Nat.cast_sub (Nat.one_le_pow t p hp.pos), Nat.cast_pow, Nat.cast_one,
      pow_orderOf_eq_one, sub_self])
  have hv_le := Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.one_lt_pow ht_pos.ne' hp.one_lt)) hpt_dvd
  have hpow_le : p ^ t ≤ q ^ n := (Nat.pow_le_pow_right hp.pos ht_le).trans_eq (pow_mul p α n)
  have hq_succ : v = qBinom q n 1 + q ^ n := by
    change qBinom q (n + 1) 1 = _; rw [qBinom_one_right, qBinom_one_right, Finset.sum_range_succ]
  have hqn_pos : 0 < qBinom q n 1 := Nat.qBinom_pos q (by omega); omega

/-- The point-hyperplane design `pgBlocks K W (n - 1)` of `PG(n, q)` (`q = p ^ α`, `2 ≤ n`) is
`EA(q ^ (n + 1))`-additive. -/
theorem corollary_pg_pointHyperplane_additive {K W : Type*} [Field K] [Fintype K]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] {p α n : ℕ} [Fact p.Prime]
    (hcard : Fintype.card K = p ^ α) (hW : Module.finrank K W = n + 1) (hn : 2 ≤ n) :
    IsAdditiveUnder (Fin (α * (n + 1)) → ZMod p) (pgBlocks K W (n - 1)) := by
  let _ : Finite W := Module.finite_of_finite K
  let _ : Fintype (ℙ K W) := Fintype.ofFinite (ℙ K W)
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hα : 1 ≤ α := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, pow_zero] at hcard; omega
  let q := Fintype.card K; let v := qBinom q (n + 1) 1
  let k := qBinom q n 1; let l := qBinom q (n - 1) 1
  have hv2 : 2 ≤ v := by
    have h2le : qBinom q 2 1 ≤ v := by
      change qBinom q 2 1 ≤ qBinom q (n + 1) 1; rw [qBinom_one_right, qBinom_one_right]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega : 2 ≤ n + 1))
    have h2 : qBinom q 2 1 = 1 + q := by simp [qBinom_one_right, Finset.sum_range_succ]
    omega
  have hkl : k - l = q ^ (n - 1) := by
    have hkn : k = l + q ^ (n - 1) := by
      dsimp only [k, l]; conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n)]
      rw [qBinom_one_right, qBinom_one_right, Finset.sum_range_succ]
    omega
  have hq_eq : q = p ^ α := hcard
  have hp_dvd : p ∣ k - l := by
    rw [hkl, hq_eq, ← pow_mul]; exact dvd_pow_self p (Nat.mul_pos hα (by omega)).ne'
  have hp_ndvd : ¬ p ∣ v := prime_not_dvd_qBinom Fact.out (hq_eq ▸ dvd_pow_self p (by omega))
  have hord : orderOf (p : ZMod v) = α * (n + 1) := by
    rw [show v = qBinom (p ^ α) (n + 1) 1 by rw [← hcard]]
    exact orderOf_prime_zmod_qBinom_eq hα hn
  exact hord ▸ theorem_cyclic_symmetric_additive (isSymmetricBIBD_pgBlocks_pred hW hn) hv2
    (pgBlocks_pred_isCyclic hW) hp_dvd hp_ndvd

/-- The desarguesian projective plane `PG(2, q)` (`q = p ^ α`) is `EA(q ^ 3)`-additive. -/
theorem corollary_pg_plane_additive {K W : Type*} [Field K] [Fintype K] [AddCommGroup W]
    [Module K W] [FiniteDimensional K W] {p α : ℕ} [Fact p.Prime]
    (hcard : Fintype.card K = p ^ α) (hW : Module.finrank K W = 3) :
    IsAdditiveUnder (Fin (α * 3) → ZMod p) (pgBlocks K W 1) := by
  simpa only [Nat.add_sub_cancel] using
    corollary_pg_pointHyperplane_additive (n := 2) hcard hW (le_refl 2)

end SingerAndProjectiveCorollary

section PaleyCorollaries

/-- For a prime `v = 4 * l + 3` and a prime `p` dividing `l + 1`, the Paley design
`Paley(v)` is additive under `Fin (orderOf (p : ZMod v)) → ZMod p`. -/
theorem corollary_paley_additive {v l p : ℕ} [Fact v.Prime] [Fact p.Prime]
    (hv_eq : v = 4 * l + 3) (hp_dvd : p ∣ l + 1) :
    IsAdditiveUnder (Fin (orderOf (p : ZMod v)) → ZMod p)
      (FiniteField.quadraticResidues (ZMod v)).differenceSetDevelopment := by
  have hp : p.Prime := Fact.out
  have hl_pos : 1 ≤ l := by
    have h2 : 2 ≤ l + 1 := hp.two_le.trans (Nat.le_of_dvd (Nat.succ_pos l) hp_dvd); omega
  have hsymm := FiniteField.isSymmetricBIBD_differenceSetDevelopment_quadraticResidues
    (F := ZMod v) (by rw [ZMod.card, hv_eq]; omega) (by rw [ZMod.card]; omega)
  rw [ZMod.card, show (v - 1) / 2 = 2 * l + 1 by omega, show (v - 3) / 4 = l by omega] at hsymm
  let _ : NeZero v := ⟨(Fact.out : v.Prime).ne_zero⟩
  have hp_ndvd : ¬ p ∣ v := fun hdvd_v ↦ hp.not_dvd_one
    ((show 4 * (l + 1) - v = 1 by omega) ▸ Nat.dvd_sub (dvd_mul_of_dvd_right hp_dvd 4) hdvd_v)
  exact theorem_cyclic_symmetric_additive hsymm (by omega)
    (isCyclicDesign_differenceSetDevelopment _)
    (by rwa [show (2 * l + 1) - l = l + 1 by omega]) hp_ndvd

/-- If `v = 2 ^ t - 1` is a Mersenne prime with `3 < v` (equivalently `3 ≤ t`), then `Paley(v)` is
almost strictly `(Fin t → ZMod 2)`-additive. -/
theorem corollary_mersenne_paley_almostStrictlyAdditive {v t : ℕ} [Fact v.Prime]
    (hv_eq : v = 2 ^ t - 1) (hv3 : 3 < v) :
    IsAlmostStrictlyAdditiveUnder (Fin t → ZMod 2)
      (FiniteField.quadraticResidues (ZMod v)).differenceSetDevelopment := by
  have ht3 : 3 ≤ t := by
    by_contra! ht2
    have hpow : 2 ^ t ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega); omega
  have hpow_split : 2 ^ t = 4 * 2 ^ (t - 2) := by
    rw [show t = 2 + (t - 2) by omega, pow_add]; norm_num
  have hpow_pos : 1 ≤ 2 ^ (t - 2) := Nat.one_le_pow (t - 2) 2 (by norm_num)
  have h2_dvd : 2 ∣ (2 ^ (t - 2) - 1) + 1 := by
    rw [Nat.sub_add_cancel hpow_pos]; exact dvd_pow_self 2 (by omega)
  have hadd_ord := corollary_paley_additive (by omega : v = 4 * (2 ^ (t - 2) - 1) + 3) h2_dvd
  let _ : NeZero v := ⟨(Fact.out : v.Prime).ne_zero⟩
  have hord : orderOf ((2 : ℕ) : ZMod v) = t := by
    refine (orderOf_eq_iff (by omega : 0 < t)).mpr ⟨?_, fun m hmt hm0 hpow ↦ ?_⟩
    · have h1 : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by norm_num)
      simpa only [Nat.cast_pow, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one] using
        congrArg ((↑) : ℕ → ZMod v) (by omega : 2 ^ t = v + 1)
    · have hdvd : v ∣ 2 ^ m - 1 := (ZMod.natCast_eq_zero_iff (2 ^ m - 1) v).mp (by
        rw [Nat.cast_sub (Nat.one_le_pow m 2 (by norm_num)), Nat.cast_pow, hpow, Nat.cast_one,
          sub_self])
      have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.one_lt_pow hm0.ne' (by norm_num))) hdvd
      have hlt : 2 ^ m < 2 ^ t := Nat.pow_lt_pow_right (by norm_num) hmt; omega
  rw [hord] at hadd_ord
  refine (isAlmostStrictlyAdditiveUnder_def (Fin t → ZMod 2) _).mpr ⟨hadd_ord, ?_⟩
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card 2, ZMod.card v, hv_eq]
  have := Nat.one_le_pow t 2 (by norm_num); omega

/-- `Paley(3)` is not additive over any abelian group `G`, since `{1}` and `{2}` are both
singleton blocks in its development. -/
theorem paley_three_not_isAdditiveUnder (G : Type*) [AddCommGroup G] :
    ¬ IsAdditiveUnder G (FiniteField.quadraticResidues (ZMod 3)).differenceSetDevelopment := by
  have hqr3 : FiniteField.quadraticResidues (ZMod 3) = ({1} : Finset (ZMod 3)) := by
    have h2_nmem : (2 : ZMod 3) ∉ FiniteField.quadraticResidues (ZMod 3) := by
      simpa [show (2 : ZMod 3) = -1 by decide] using
        FiniteField.notMem_quadraticResidues_neg_one_of_card_mod_four_eq_three
          (F := ZMod 3) (by decide)
    ext x; have hxq : x = (x.val : ZMod 3) := (ZMod.natCast_zmod_val x).symm
    rcases (by have := ZMod.val_lt x; omega : x.val = 0 ∨ x.val = 1 ∨ x.val = 2) with h | h | h
    · rw [hxq, h]; simp
    · rw [hxq, h]; simp
    · rw [hxq, h]; exact iff_of_false h2_nmem (by decide)
  intro hadd; rcases (isAdditiveUnder_iff G).mp hadd with ⟨f, hinj, hsum⟩
  rw [hqr3] at hsum
  have h12 : (1 : ZMod 3) = 2 := hinj
    ((by simpa using hsum {1} (Finset.mem_differenceSetDevelopment_iff.mpr ⟨0, by simp⟩) :
      f 1 = 0).trans
    (by simpa using hsum {2} (Finset.mem_differenceSetDevelopment_iff.mpr
      ⟨1, by simp [show (1 : ZMod 3) + 1 = 2 by decide]⟩) : f 2 = 0).symm)
  revert h12; decide

/-- Sharpness counterexample at `t = 2` (`v = 2 ^ 2 - 1 = 3`): `3` is prime, yet `Paley(3)` is
not additive over any abelian group `G` (hence not almost strictly
`(Fin 2 → ZMod 2)`-additive). -/
theorem paley_three_not_additive_counterexample :
    (2 ^ 2 - 1).Prime ∧
      (∀ (G : Type*) [AddCommGroup G],
        ¬ IsAdditiveUnder G (FiniteField.quadraticResidues (ZMod 3)).differenceSetDevelopment) ∧
      ¬ IsAlmostStrictlyAdditiveUnder (Fin 2 → ZMod 2)
        (FiniteField.quadraticResidues (ZMod 3)).differenceSetDevelopment :=
  ⟨by decide, fun G _ ↦ paley_three_not_isAdditiveUnder G, fun h ↦
    paley_three_not_isAdditiveUnder (Fin 2 → ZMod 2)
      ((isAlmostStrictlyAdditiveUnder_def (Fin 2 → ZMod 2)
        (FiniteField.quadraticResidues (ZMod 3)).differenceSetDevelopment ▸ h).1)⟩

end PaleyCorollaries

end

end Papers.arxiv_2307_08134
