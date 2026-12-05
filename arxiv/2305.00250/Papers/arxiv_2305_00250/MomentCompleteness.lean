module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianfeng Ning, Fuqun Han, Jun Zou, "A
   direct sampling-based deep learning approach for inverse medium scattering problems",
   arXiv:2305.00250, https://arxiv.org/abs/2305.00250, DOI:
   https://doi.org/10.1088/1361-6420/ad0dba. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00250.Defs
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Moment Completeness on Euclidean Spheres via Stone–Weierstrass

Proves that any integrable function `g : ∂B(0, R) → ℂ` whose polynomial moments
`∫_S g(y) ⟨v, y⟩^m dS(y)` vanish for all unit vectors `v ∈ 𝕊^{N-1}` and all `m ∈ ℕ` must vanish
almost everywhere with respect to `sphereSurfaceMeasure N R`:

* Polarization identity expressing products `∏_{r : Fin d} x_r` as alternating sums of `d`-th
  powers.
* Point-separating subalgebra spanned by `{y ↦ ⟨w, y⟩^m | w ∈ ℝ^N, m ∈ ℕ}` in `C(∂B(0, R), ℝ)`
  and uniform density via `ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints`.
* Borel set-integral vanishing via closed-set bump approximations and Dynkin's `π`-`λ` theorem,
  concluding `g =ᵐ[sphereSurfaceMeasure N R] 0`.

## Source correspondence

* `dl_dsm27april23.tex` (`arXiv:2305.00250`):
  * Theorem 1: completeness of multipole/directional moments on `S = ∂B(0, R)`.
-/

public section

noncomputable section

open Complex MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2305_00250

/-! ### Polarization identity for `d`-fold products -/

private theorem sum_powset_alternating_pow_const (d : ℕ) :
    ∑ I : Finset (Fin d), (-1 : ℝ) ^ (d - I.card) = 0 ^ d := by
  have h1 : ∑ I : Finset (Fin d), (-1 : ℝ) ^ (d - I.card) =
      ∑ k ∈ Finset.range (d + 1), (Nat.choose d k : ℝ) * (-1 : ℝ) ^ (d - k) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (d + 1))
      (fun I _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans I.card_le_univ (by simp))))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_congr rfl (fun I hI ↦ by
      have hkI : I.card = k := (Finset.mem_filter.mp hI).2
      rw [hkI]), Finset.sum_const, Finset.card_filter]
    have hcard : (Finset.univ.filter (fun I : Finset (Fin d) ↦ I.card = k)).card =
        Nat.choose d k := by
      have hsub : Finset.univ.filter (fun I : Finset (Fin d) ↦ I.card = k) =
          (Finset.univ : Finset (Fin d)).powersetCard k := by
        ext I; simp
      rw [hsub, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hsum_filter : (∑ i : Finset (Fin d), if i.card = k then 1 else 0) =
        (Finset.univ.filter (fun I : Finset (Fin d) ↦ I.card = k)).card := by
      rw [Finset.card_filter]
    rw [hsum_filter, hcard, nsmul_eq_mul]
  rw [h1]
  have hbin := add_pow (1 : ℝ) (-1 : ℝ) d
  simp only [add_neg_cancel, one_pow, one_mul] at hbin
  rw [hbin]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private theorem sum_powset_alternating_zero_of_notMem {d : ℕ} (r₀ : Fin d)
    (x : Fin d → ℝ) (hx : x r₀ = 0) :
    ∑ I : Finset (Fin d), (-1 : ℝ) ^ (d - I.card) * (∑ r ∈ I, x r) ^ d = 0 := by
  have hsplit :
      ∑ I : Finset (Fin d), (-1 : ℝ) ^ (d - I.card) * (∑ r ∈ I, x r) ^ d =
      (∑ I ∈ Finset.univ.filter (fun I : Finset (Fin d) ↦ r₀ ∉ I),
        (-1 : ℝ) ^ (d - I.card) * (∑ r ∈ I, x r) ^ d) +
      (∑ I ∈ Finset.univ.filter (fun I : Finset (Fin d) ↦ r₀ ∈ I),
        (-1 : ℝ) ^ (d - I.card) * (∑ r ∈ I, x r) ^ d) := by
    have hpart := Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (Finset (Fin d))))
      (p := fun I : Finset (Fin d) ↦ r₀ ∉ I)
      (f := fun I : Finset (Fin d) ↦ (-1 : ℝ) ^ (d - I.card) * (∑ r ∈ I, x r) ^ d)
    simp only [not_not] at hpart
    exact hpart.symm
  rw [hsplit]
  have hbij :
      ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin d) ↦ r₀ ∈ I),
        (-1 : ℝ) ^ (d - I.card) * (∑ r ∈ I, x r) ^ d =
      ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin d) ↦ r₀ ∉ I),
        (-1 : ℝ) ^ (d - (insert r₀ I).card) * (∑ r ∈ insert r₀ I, x r) ^ d := by
    refine Finset.sum_nbij (fun I ↦ I.erase r₀)
      (fun I _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase r₀ I⟩)
      (fun I₁ hI₁ I₂ hI₂ heq ↦ ?_)
      (fun J hJ ↦ ⟨insert r₀ J,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self r₀ J⟩,
        Finset.erase_insert (Finset.mem_filter.mp hJ).2⟩)
      (fun I hI ↦ ?_)
    · have hr₁ : r₀ ∈ I₁ := (Finset.mem_filter.mp hI₁).2
      have hr₂ : r₀ ∈ I₂ := (Finset.mem_filter.mp hI₂).2
      rw [← Finset.insert_erase hr₁, ← Finset.insert_erase hr₂]
      exact congrArg (insert r₀) heq
    · have hr : r₀ ∈ I := (Finset.mem_filter.mp hI).2
      rw [Finset.insert_erase hr]
  rw [hbij, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun I hI ↦ ?_
  have hr : r₀ ∉ I := (Finset.mem_filter.mp hI).2
  have hcard_lt : I.card < d := by
    have hss : I ⊂ Finset.univ := ⟨Finset.subset_univ I, fun h ↦ hr (h (Finset.mem_univ r₀))⟩
    simpa using Finset.card_lt_card hss
  rw [Finset.card_insert_of_notMem hr, Finset.sum_insert hr, hx, zero_add]
  have hsub : d - I.card = (d - (I.card + 1)) + 1 := by omega
  rw [hsub, pow_succ]
  ring

/-- Polarization identity:
`d! * ∏ r : Fin d, x r = ∑ I : Finset (Fin d), (-1)^(d - |I|) (∑ r ∈ I, x r)^d`. -/
theorem factorial_mul_prod_eq_sum_powset (d : ℕ) (x : Fin d → ℝ) :
    (d.factorial : ℝ) * ∏ r : Fin d, x r =
      ∑ I : Finset (Fin d), (-1 : ℝ) ^ (d - I.card) * (∑ r ∈ I, x r) ^ d := by
  by_cases hzero : ∃ r₀ : Fin d, x r₀ = 0
  · obtain ⟨r₀, hr₀⟩ := hzero
    have hprod0 : ∏ r : Fin d, x r = 0 := Finset.prod_eq_zero (Finset.mem_univ r₀) hr₀
    rw [hprod0, mul_zero, sum_powset_alternating_zero_of_notMem r₀ x hr₀]
  · push Not at hzero
    induction d with
    | zero => simp
    | succ d ih =>
      let x' : Fin d → ℝ := fun i ↦ x i.succ
      have hx' : ∀ i : Fin d, x' i ≠ 0 := fun i ↦ hzero i.succ
      have hsplit :
          ∑ I : Finset (Fin (d + 1)), (-1 : ℝ) ^ (d + 1 - I.card) * (∑ r ∈ I, x r) ^ (d + 1) =
          (∑ J : Finset (Fin d),
            (-1 : ℝ) ^ (d + 1 - J.card) * (∑ i ∈ J, x' i) ^ (d + 1)) +
          (∑ J : Finset (Fin d),
            (-1 : ℝ) ^ (d - J.card) * (x 0 + ∑ i ∈ J, x' i) ^ (d + 1)) := by
        let embFn : Finset (Fin d) → Finset (Fin (d + 1)) :=
          fun J ↦ J.map ⟨Fin.succ, Fin.succ_injective d⟩
        have hemb_inj : Function.Injective embFn := fun J₁ J₂ h ↦ by
          ext i
          have := Finset.ext_iff.mp h i.succ
          simpa [embFn] using this
        have hdisj : Disjoint (Finset.univ.image embFn)
            (Finset.univ.image (fun J ↦ insert 0 (embFn J))) := by
          rw [Finset.disjoint_left]
          intro I hI₁ hI₂
          obtain ⟨J₁, _, rfl⟩ := Finset.mem_image.mp hI₁
          obtain ⟨J₂, _, hJ₂⟩ := Finset.mem_image.mp hI₂
          have h0mem : (0 : Fin (d + 1)) ∈ insert 0 (embFn J₂) := Finset.mem_insert_self _ _
          rw [hJ₂] at h0mem
          simp [embFn] at h0mem
        have huniv : (Finset.univ : Finset (Finset (Fin (d + 1)))) =
            Finset.univ.image embFn ∪ Finset.univ.image (fun J ↦ insert 0 (embFn J)) := by
          ext I
          simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
          by_cases h0I : (0 : Fin (d + 1)) ∈ I
          · right
            refine ⟨I.preimage Fin.succ (Fin.succ_injective d).injOn, ?_⟩
            ext r
            cases r using Fin.cases with
            | zero => simp [h0I]
            | succ i => simp [embFn]
          · left
            refine ⟨I.preimage Fin.succ (Fin.succ_injective d).injOn, ?_⟩
            ext r
            cases r using Fin.cases with
            | zero => simp [embFn, h0I, Fin.succ_ne_zero]
            | succ i => simp [embFn]
        rw [huniv, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ hemb_inj h),
          Finset.sum_image (fun J₁ _ J₂ _ h ↦ by
            apply hemb_inj
            ext r
            have := Finset.ext_iff.mp h r
            cases r using Fin.cases with
            | zero => simp [embFn]
            | succ i => simpa [embFn] using this)]
        congr 1
        · refine Finset.sum_congr rfl fun J _ ↦ ?_
          dsimp only [embFn, x']
          rw [Finset.card_map, Finset.sum_map]
          rfl
        · refine Finset.sum_congr rfl fun J _ ↦ ?_
          have h0n : (0 : Fin (d + 1)) ∉ embFn J := by simp [embFn]
          dsimp only [embFn, x'] at h0n ⊢
          rw [Finset.card_insert_of_notMem h0n, Finset.card_map, Finset.sum_insert h0n,
            Finset.sum_map, Nat.succ_sub_succ_eq_sub]
          rfl
      rw [hsplit]
      have hbin :
          ∑ J : Finset (Fin d),
            (-1 : ℝ) ^ (d - J.card) * (x 0 + ∑ i ∈ J, x' i) ^ (d + 1) =
          ∑ k ∈ Finset.range (d + 2),
            (Nat.choose (d + 1) k : ℝ) * x 0 ^ k *
              ∑ J : Finset (Fin d), (-1 : ℝ) ^ (d - J.card) * (∑ i ∈ J, x' i) ^ (d + 1 - k) := by
        simp_rw [add_pow, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hpull : ∀ J : Finset (Fin d),
            (-1 : ℝ) ^ (d - J.card) *
              (x 0 ^ k * (∑ i ∈ J, x' i) ^ (d + 1 - k) * (Nat.choose (d + 1) k : ℝ)) =
            ((Nat.choose (d + 1) k : ℝ) * x 0 ^ k) *
              ((-1 : ℝ) ^ (d - J.card) * (∑ i ∈ J, x' i) ^ (d + 1 - k)) := fun _ ↦ by ring
        simp_rw [hpull]
      rw [hbin, Finset.sum_range_succ', Finset.sum_range_succ']
      have hk0 :
          (∑ J : Finset (Fin d),
            (-1 : ℝ) ^ (d + 1 - J.card) * (∑ i ∈ J, x' i) ^ (d + 1)) +
          (Nat.choose (d + 1) 0 : ℝ) * x 0 ^ 0 *
            (∑ J : Finset (Fin d),
              (-1 : ℝ) ^ (d - J.card) * (∑ i ∈ J, x' i) ^ (d + 1 - 0)) = 0 := by
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, tsub_zero]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun J _ ↦ ?_
        have hJle : J.card ≤ d := le_trans J.card_le_univ (by simp)
        have hsub : d + 1 - J.card = (d - J.card) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      have hkge2 :
          ∑ k ∈ Finset.range d,
            (Nat.choose (d + 1) (k + 2) : ℝ) * x 0 ^ (k + 2) *
              ∑ J : Finset (Fin d),
                (-1 : ℝ) ^ (d - J.card) * (∑ i ∈ J, x' i) ^ (d + 1 - (k + 2)) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hklt : k < d := Finset.mem_range.mp hk
        set m := d + 1 - (k + 2)
        have hm : m < d := by omega
        have hpow_J : ∀ J : Finset (Fin d),
            (∑ i ∈ J, x' i) ^ m =
            ∑ f : Fin m → Fin d, ∏ a : Fin m, (if f a ∈ J then x' (f a) else 0) := by
          intro J
          have hsumJ : ∑ i ∈ J, x' i = ∑ i : Fin d, (if i ∈ J then x' i else 0) := by
            rw [Finset.sum_ite_mem, Finset.univ_inter]
          have hconstProd :
              (∏ _ : Fin m, ∑ i : Fin d, (if i ∈ J then x' i else 0)) =
              (∑ i : Fin d, (if i ∈ J then x' i else 0)) ^ m := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [hsumJ, ← hconstProd,
            Fintype.prod_sum (fun (_ : Fin m) (i : Fin d) ↦ if i ∈ J then x' i else 0)]
        have hpow_expand :
            ∑ J : Finset (Fin d), (-1 : ℝ) ^ (d - J.card) * (∑ i ∈ J, x' i) ^ m =
            ∑ f : Fin m → Fin d, (∏ a : Fin m, x' (f a)) *
              ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin d) ↦ ∀ a : Fin m, f a ∈ J),
                (-1 : ℝ) ^ (d - J.card) := by
          simp_rw [hpow_J, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun J _ ↦ ?_
          split_ifs with hfJ
          · have hprod_eq :
                (∏ a : Fin m, if f a ∈ J then x' (f a) else 0) = ∏ a : Fin m, x' (f a) :=
              Finset.prod_congr rfl fun a _ ↦ by simp [hfJ a]
            rw [hprod_eq]
            ring
          · push Not at hfJ
            obtain ⟨a, ha⟩ := hfJ
            have : ∏ b : Fin m, (if f b ∈ J then x' (f b) else 0) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ a)
                (ite_eq_right fun h ↦ False.elim (ha h))
            rw [this, mul_zero]
        have hinner0 :
            ∑ J : Finset (Fin d), (-1 : ℝ) ^ (d - J.card) * (∑ i ∈ J, x' i) ^ m = 0 := by
          rw [hpow_expand]
          refine Finset.sum_eq_zero fun f _ ↦ ?_
          let S₀ : Finset (Fin d) := Finset.univ.image f
          have hS₀_card : S₀.card < d :=
            lt_of_le_of_lt Finset.card_image_le (by simpa using hm)
          have hrem : 0 < d - S₀.card := by omega
          let remType := {i : Fin d // i ∉ S₀}
          have hrem_card : Fintype.card remType = d - S₀.card := by
            rw [Fintype.card_subtype_compl]
            simp
          let eKFn : Finset remType → Finset (Fin d) :=
            fun K ↦ S₀ ∪ K.map ⟨Subtype.val, Subtype.val_injective⟩
          have heK_inj : Function.Injective eKFn := fun K₁ K₂ h ↦ by
            ext ⟨i, hi⟩
            have := Finset.ext_iff.mp h i
            simp only [eKFn, Finset.mem_union, hi, false_or, Finset.mem_map,
              Function.Embedding.coeFn_mk] at this
            exact ⟨fun h₁ ↦ by obtain ⟨⟨j, hj⟩, hjK, rfl⟩ := this.mp ⟨⟨i, hi⟩, h₁, rfl⟩; exact hjK,
              fun h₂ ↦ by obtain ⟨⟨j, hj⟩, hjK, rfl⟩ := this.mpr ⟨⟨i, hi⟩, h₂, rfl⟩; exact hjK⟩
          have hfilt :
              Finset.univ.filter (fun J : Finset (Fin d) ↦ ∀ a : Fin m, f a ∈ J) =
              Finset.univ.image eKFn := by
            ext J
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hJ
              refine ⟨J.subtype (fun i ↦ i ∉ S₀), ?_⟩
              ext i
              dsimp only [eKFn, S₀]
              simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
                Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_subtype]
              by_cases hi : ∃ a, f a = i
              · obtain ⟨a, rfl⟩ := hi
                exact iff_of_true (Or.inl ⟨a, rfl⟩) (hJ a)
              · have hniS : i ∉ Finset.univ.image f := by simpa using hi
                exact ⟨fun h ↦ by
                  rcases h with h | ⟨x, hx, rfl⟩
                  · exact False.elim (hi h)
                  · exact hx,
                  fun h ↦ Or.inr ⟨⟨i, hniS⟩, h, rfl⟩⟩
            · rintro ⟨K, rfl⟩ a
              exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
          rw [hfilt, Finset.sum_image (fun _ _ _ _ h ↦ heK_inj h)]
          have hsum_alt :
              ∑ K : Finset remType, (-1 : ℝ) ^ (d - (eKFn K).card) =
              ∑ K : Finset remType, (-1 : ℝ) ^ ((d - S₀.card) - K.card) := by
            refine Finset.sum_congr rfl fun K _ ↦ ?_
            have hdisjK : Disjoint S₀ (K.map ⟨Subtype.val, Subtype.val_injective⟩) := by
              rw [Finset.disjoint_left]
              intro i hiS hiK
              obtain ⟨⟨_, hni⟩, _, rfl⟩ := Finset.mem_map.mp hiK
              exact hni hiS
            have hcardK : (eKFn K).card = S₀.card + K.card := by
              dsimp only [eKFn]
              rw [Finset.card_union_of_disjoint hdisjK, Finset.card_map]
            rw [hcardK]
            congr 1
            omega
          rw [hsum_alt]
          let eqv := Fintype.equivFinOfCardEq hrem_card
          have hreindex :
              ∑ K : Finset remType, (-1 : ℝ) ^ ((d - S₀.card) - K.card) =
              ∑ I : Finset (Fin (d - S₀.card)), (-1 : ℝ) ^ ((d - S₀.card) - I.card) := by
            refine Finset.sum_nbij (fun K ↦ K.map eqv.toEmbedding)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun K₁ _ K₂ _ h ↦ Finset.map_injective eqv.toEmbedding h)
              (fun I _ ↦ ⟨I.map eqv.symm.toEmbedding, Finset.mem_univ _, by
                ext x; simp⟩)
              (fun K _ ↦ by simp)
          rw [hreindex, sum_powset_alternating_pow_const, zero_pow hrem.ne', mul_zero]
        rw [hinner0, mul_zero]
      have htot :
          (∑ J : Finset (Fin d),
            (-1 : ℝ) ^ (d + 1 - J.card) * (∑ i ∈ J, x' i) ^ (d + 1)) +
          ((∑ k ∈ Finset.range d,
            (Nat.choose (d + 1) (k + 2) : ℝ) * x 0 ^ (k + 2) *
              ∑ J : Finset (Fin d),
                (-1 : ℝ) ^ (d - J.card) * (∑ i ∈ J, x' i) ^ (d + 1 - (k + 2))) +
           (Nat.choose (d + 1) 1 : ℝ) * x 0 ^ 1 *
            ∑ J : Finset (Fin d),
              (-1 : ℝ) ^ (d - J.card) * (∑ i ∈ J, x' i) ^ (d + 1 - 1) +
           (Nat.choose (d + 1) 0 : ℝ) * x 0 ^ 0 *
            ∑ J : Finset (Fin d),
              (-1 : ℝ) ^ (d - J.card) * (∑ i ∈ J, x' i) ^ (d + 1 - 0)) =
          (Nat.choose (d + 1) 1 : ℝ) * x 0 ^ 1 *
            ∑ J : Finset (Fin d),
              (-1 : ℝ) ^ (d - J.card) * (∑ i ∈ J, x' i) ^ d := by
        rw [hkge2, zero_add, Nat.succ_sub_succ_eq_sub, tsub_zero]
        linear_combination hk0
      rw [htot, ← ih x' hx']
      simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one, pow_one,
        Nat.factorial_succ, Fin.prod_univ_succ]
      push_cast
      ring

/-! ### Moment vanishing on `∂B(0, R)` implies `g =ᵐ 0` -/

private theorem integrable_mul_ofReal_continuousMap {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    {g : X → ℂ} (hg : Integrable g μ) (φ : C(X, ℝ)) :
    Integrable (fun y : X ↦ g y * ((φ y : ℝ) : ℂ)) μ := by
  have hcont : Continuous (fun y : X ↦ ((φ y : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp φ.continuous
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  have heq : (fun y : X ↦ g y * ((φ y : ℝ) : ℂ)) =
      fun y : X ↦ ((φ y : ℝ) : ℂ) * g y := by
    ext y; ring
  rw [heq]
  exact hg.bdd_mul (c := C) hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ hC y (mem_univ y))

/-- Upgrading vanishing of `∫_S g(y) ⟨v, y⟩^m dS(y)` from unit vectors `‖v‖ = 1` to all
`w : Euc N` when `2 ≤ N`. -/
theorem integral_mul_inner_pow_eq_zero_of_unit {N : ℕ} (hN : 2 ≤ N) (R : ℝ)
    {g : sphere (0 : Euc N) R → ℂ}
    (hmom : ∀ v : Euc N, ‖v‖ = 1 → ∀ m : ℕ,
      ∫ y : sphere (0 : Euc N) R, g y * ((⟪v, (y : Euc N)⟫_ℝ : ℝ) : ℂ) ^ m
        ∂sphereSurfaceMeasure N R = 0)
    (w : Euc N) (m : ℕ) :
    ∫ y : sphere (0 : Euc N) R, g y * ((⟪w, (y : Euc N)⟫_ℝ : ℝ) : ℂ) ^ m
      ∂sphereSurfaceMeasure N R = 0 := by
  by_cases hw : w = 0
  · subst hw
    cases m with
    | zero =>
      let v0 : Euc N := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
      have hv0 : ‖v0‖ = 1 := by simp [v0]
      simpa using hmom v0 hv0 0
    | succ m =>
      simp
  · have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw
    set v : Euc N := ‖w‖⁻¹ • w
    have hv : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwnorm.le), inv_mul_cancel₀ hwnorm.ne']
    have hw_eq : w = ‖w‖ • v := by
      rw [smul_smul, mul_inv_cancel₀ hwnorm.ne', one_smul]
    have hintegrand :
        (fun y : sphere (0 : Euc N) R ↦ g y * ((⟪w, (y : Euc N)⟫_ℝ : ℝ) : ℂ) ^ m) =
        fun y : sphere (0 : Euc N) R ↦
          ((‖w‖ ^ m : ℝ) : ℂ) * (g y * ((⟪v, (y : Euc N)⟫_ℝ : ℝ) : ℂ) ^ m) := by
      ext y
      conv_lhs => rw [hw_eq]
      rw [real_inner_smul_left, Complex.ofReal_mul, mul_pow]
      push_cast
      ring
    rw [hintegrand, integral_const_mul, hmom v hv m, mul_zero]

/-- If `g : ∂B(0, R) → ℂ` is integrable and `∫_S g(y) ⟨v, y⟩^m dS(y) = 0` for all `‖v‖ = 1`
and `m : ℕ`, then `∫_S g(y) φ(y) dS(y) = 0` for every continuous function `φ : C(∂B(0, R), ℝ)`. -/
theorem integral_mul_continuousMap_eq_zero {N : ℕ} (hN : 2 ≤ N) (R : ℝ)
    {g : sphere (0 : Euc N) R → ℂ} (hg : Integrable g (sphereSurfaceMeasure N R))
    (hmom : ∀ v : Euc N, ‖v‖ = 1 → ∀ m : ℕ,
      ∫ y : sphere (0 : Euc N) R, g y * ((⟪v, (y : Euc N)⟫_ℝ : ℝ) : ℂ) ^ m
        ∂sphereSurfaceMeasure N R = 0)
    (φ : C(sphere (0 : Euc N) R, ℝ)) :
    ∫ y : sphere (0 : Euc N) R, g y * ((φ y : ℝ) : ℂ) ∂sphereSurfaceMeasure N R = 0 := by
  let S := sphere (0 : Euc N) R
  let μ := sphereSurfaceMeasure N R
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc N) R)
  let genFns : Set C(S, ℝ) :=
    {ψ : C(S, ℝ) | ∃ (w : Euc N) (m : ℕ), ∀ y : S, ψ y = ⟪w, (y : Euc N)⟫_ℝ ^ m}
  let M : Submodule ℝ C(S, ℝ) := Submodule.span ℝ genFns
  have hM_int : ∀ ψ ∈ M, ∫ y : S, g y * ((ψ y : ℝ) : ℂ) ∂μ = 0 := by
    intro ψ hψ
    induction hψ using Submodule.span_induction with
    | mem ψ hgen =>
      obtain ⟨w, m, hψ_eq⟩ := hgen
      have heq : (fun y : S ↦ g y * ((ψ y : ℝ) : ℂ)) =
          fun y : S ↦ g y * ((⟪w, (y : Euc N)⟫_ℝ : ℝ) : ℂ) ^ m := by
        ext y
        rw [hψ_eq y]
        push_cast
        rfl
      rw [heq]
      exact integral_mul_inner_pow_eq_zero_of_unit hN R hmom w m
    | zero =>
      simp only [ContinuousMap.coe_zero, Pi.zero_apply, Complex.ofReal_zero, mul_zero]
      exact integral_zero _ _
    | add ψ₁ ψ₂ _ _ ih₁ ih₂ =>
      have heq : (fun y : S ↦ g y * (((ψ₁ + ψ₂) y : ℝ) : ℂ)) =
          fun y : S ↦ g y * ((ψ₁ y : ℝ) : ℂ) + g y * ((ψ₂ y : ℝ) : ℂ) := by
        ext y
        simp [mul_add]
      rw [heq, integral_add (integrable_mul_ofReal_continuousMap hg ψ₁)
        (integrable_mul_ofReal_continuousMap hg ψ₂), ih₁, ih₂, add_zero]
    | smul c ψ _ ih =>
      have heq : (fun y : S ↦ g y * (((c • ψ) y : ℝ) : ℂ)) =
          fun y : S ↦ (c : ℂ) * (g y * ((ψ y : ℝ) : ℂ)) := by
        ext y
        simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
        ring
      rw [heq, integral_const_mul, ih, mul_zero]
  -- `M` is closed under `1` and multiplication, hence forms a subalgebra separating points
  have hM_one : (1 : C(S, ℝ)) ∈ M :=
    Submodule.subset_span ⟨0, 0, fun _ ↦ by simp⟩
  have hM_mul : ∀ ψ₁ ∈ M, ∀ ψ₂ ∈ M, ψ₁ * ψ₂ ∈ M := by
    intro ψ₁ hψ₁ ψ₂ hψ₂
    induction hψ₁ using Submodule.span_induction generalizing ψ₂ with
    | mem ψ₁ hgen₁ =>
      induction hψ₂ using Submodule.span_induction with
      | mem ψ₂ hgen₂ =>
        obtain ⟨w₁, m₁, h₁⟩ := hgen₁
        obtain ⟨w₂, m₂, h₂⟩ := hgen₂
        let d := m₁ + m₂
        let wSeq : Fin d → Euc N := fun r ↦ if r.1 < m₁ then w₁ else w₂
        let termFn : Finset (Fin d) → C(S, ℝ) := fun I ↦
          ⟨fun y : S ↦ ⟪∑ r ∈ I, wSeq r, (y : Euc N)⟫_ℝ ^ d, by fun_prop⟩
        have hterm_mem : ∀ I : Finset (Fin d), termFn I ∈ M := fun I ↦
          Submodule.subset_span ⟨∑ r ∈ I, wSeq r, d, fun _ ↦ rfl⟩
        have hprod_eq : ψ₁ * ψ₂ =
            ((d.factorial : ℝ)⁻¹) •
              ∑ I : Finset (Fin d), ((-1 : ℝ) ^ (d - I.card)) • termFn I := by
          ext y
          simp only [ContinuousMap.mul_apply, ContinuousMap.coe_smul, ContinuousMap.coe_sum,
            Pi.smul_apply, Finset.sum_apply, smul_eq_mul, termFn, ContinuousMap.coe_mk]
          rw [h₁ y, h₂ y]
          have hpow_prod :
              ⟪w₁, (y : Euc N)⟫_ℝ ^ m₁ * ⟪w₂, (y : Euc N)⟫_ℝ ^ m₂ =
              ∏ r : Fin d, ⟪wSeq r, (y : Euc N)⟫_ℝ := by
            rw [Fin.prod_univ_add]
            congr 1
            · have hconst1 :
                  (fun i : Fin m₁ ↦ ⟪wSeq (Fin.castAdd m₂ i), (y : Euc N)⟫_ℝ) =
                  fun _ ↦ ⟪w₁, (y : Euc N)⟫_ℝ := funext fun i ↦ by
                simp [wSeq, i.2]
              simp only [hconst1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            · have hconst2 :
                  (fun j : Fin m₂ ↦ ⟪wSeq (Fin.natAdd m₁ j), (y : Euc N)⟫_ℝ) =
                  fun _ ↦ ⟪w₂, (y : Euc N)⟫_ℝ := funext fun j ↦ by
                have hnot : ¬ (m₁ + j.1 < m₁) := by omega
                simp [wSeq, hnot]
              simp only [hconst2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [hpow_prod]
          have hpol := factorial_mul_prod_eq_sum_powset d (fun r : Fin d ↦ ⟪wSeq r, (y : Euc N)⟫_ℝ)
          have hfac : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
          have hinner_sum : ∀ I : Finset (Fin d),
              (∑ r ∈ I, ⟪wSeq r, (y : Euc N)⟫_ℝ) = ⟪∑ r ∈ I, wSeq r, (y : Euc N)⟫_ℝ := fun I ↦
            (sum_inner I wSeq (y : Euc N)).symm
          simp_rw [hinner_sum] at hpol
          rw [← hpol, inv_mul_cancel_left₀ hfac]
        rw [hprod_eq]
        exact Submodule.smul_mem M _ (Submodule.sum_mem M fun I _ ↦
          Submodule.smul_mem M _ (hterm_mem I))
      | zero => simp
      | add a b _ _ iha ihb => rw [mul_add]; exact M.add_mem iha ihb
      | smul c a _ iha => rw [mul_smul_comm]; exact M.smul_mem c iha
    | zero => simp
    | add a b _ _ iha ihb => rw [add_mul]; exact M.add_mem (iha ψ₂ hψ₂) (ihb ψ₂ hψ₂)
    | smul c a _ iha => rw [smul_mul_assoc]; exact M.smul_mem c (iha ψ₂ hψ₂)
  let A : Subalgebra ℝ C(S, ℝ) :=
    { carrier := M
      mul_mem' := fun ha hb ↦ hM_mul _ ha _ hb
      one_mem' := hM_one
      add_mem' := fun ha hb ↦ M.add_mem ha hb
      zero_mem' := M.zero_mem
      algebraMap_mem' := fun r ↦ by
        have h : algebraMap ℝ C(S, ℝ) r = r • (1 : C(S, ℝ)) := Algebra.algebraMap_eq_smul_one r
        rw [h]
        exact M.smul_mem r hM_one }
  have hA_sep : A.SeparatesPoints := by
    intro y₁ y₂ hne
    have hcoe_ne : (y₁ : Euc N) ≠ (y₂ : Euc N) := fun h ↦ hne (Subtype.ext h)
    let w : Euc N := (y₁ : Euc N) - (y₂ : Euc N)
    have hw : w ≠ 0 := sub_ne_zero.mpr hcoe_ne
    let ψw : C(S, ℝ) := ⟨fun y : S ↦ ⟪w, (y : Euc N)⟫_ℝ, by fun_prop⟩
    have hψw_mem : ψw ∈ A := Submodule.subset_span ⟨w, 1, fun _ ↦ by simp [ψw]⟩
    refine ⟨ψw, ⟨ψw, hψw_mem, rfl⟩, ?_⟩
    intro heq
    have hdiff : ψw y₁ - ψw y₂ = 0 := sub_eq_zero.mpr heq
    have hinner_diff : ψw y₁ - ψw y₂ = ‖w‖ ^ 2 := by
      simp only [ψw, ContinuousMap.coe_mk, ← inner_sub_right, w, real_inner_self_eq_norm_sq]
    rw [hinner_diff] at hdiff
    exact (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)) hdiff
  have hA_dense : A.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hA_sep
  have hφ_mem : φ ∈ closure (A : Set C(S, ℝ)) := by
    have hmem : φ ∈ A.topologicalClosure := by
      rw [hA_dense]
      trivial
    exact hmem
  rw [mem_closure_iff_seq_limit] at hφ_mem
  obtain ⟨uSeq, huMem, huTendsto⟩ := hφ_mem
  have hint_seq : ∀ n : ℕ, ∫ y : S, g y * ((uSeq n y : ℝ) : ℂ) ∂μ = 0 :=
    fun n ↦ hM_int (uSeq n) (huMem n)
  have htendsto_int :
      Filter.Tendsto (fun n : ℕ ↦ ∫ y : S, g y * ((uSeq n y : ℝ) : ℂ) ∂μ) Filter.atTop
        (𝓝 (∫ y : S, g y * ((φ y : ℝ) : ℂ) ∂μ)) := by
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp huTendsto 1 zero_lt_one
    let B : ℝ := ‖φ‖ + 1 + ∑ k ∈ Finset.range N₀, ‖uSeq k‖
    have hB : ∀ n : ℕ, ‖uSeq n‖ ≤ B := by
      intro n
      by_cases hn : N₀ ≤ n
      · have hd : dist (uSeq n) φ < 1 := hN₀ n hn
        rw [dist_eq_norm] at hd
        have htri : ‖uSeq n‖ ≤ ‖φ‖ + ‖uSeq n - φ‖ := by
          simpa using norm_add_le φ (uSeq n - φ)
        have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N₀, ‖uSeq k‖ :=
          Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        dsimp only [B]
        linarith
      · have hnlt : n ∈ Finset.range N₀ := Finset.mem_range.mpr (by omega)
        have hle : ‖uSeq n‖ ≤ ∑ k ∈ Finset.range N₀, ‖uSeq k‖ :=
          Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) hnlt
        dsimp only [B]
        linarith [norm_nonneg φ]
    refine tendsto_integral_of_dominated_convergence (fun y : S ↦ ‖g y‖ * B)
      (fun n ↦ (integrable_mul_ofReal_continuousMap hg (uSeq n)).aestronglyMeasurable)
      (hg.norm.mul_const B)
      (fun n ↦ Filter.Eventually.of_forall fun y ↦ ?_)
      (Filter.Eventually.of_forall fun y ↦ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact le_trans (ContinuousMap.norm_coe_le_norm (uSeq n) y) (hB n)
    · have hev := ContinuousMap.tendsto_iff_tendstoUniformly.mp huTendsto
      have hpt := hev.tendsto_at y
      exact tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hpt)
  simp_rw [hint_seq] at htendsto_int
  exact tendsto_nhds_unique htendsto_int tendsto_const_nhds

/-- On any metric space `X` with a Borel measure `μ`, if a real integrable function `h`
satisfies `∫ x, h x * φ x ∂μ = 0` for all `φ : C(X, ℝ)`, then `h =ᵐ[μ] 0`. -/
theorem ae_eq_zero_of_forall_continuousMap_real_integral_eq_zero {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    {h : X → ℝ} (hh : Integrable h μ)
    (horth : ∀ φ : C(X, ℝ), ∫ x : X, h x * φ x ∂μ = 0) :
    h =ᵐ[μ] 0 := by
  have hclosed : ∀ F : Set X, IsClosed F → ∫ x in F, h x ∂μ = 0 := by
    intro F hF
    by_cases hFne : F = ∅
    · subst hFne; simp
    · have hF_nonempty : F.Nonempty := Set.nonempty_iff_ne_empty.mpr hFne
      let φn : ℕ → C(X, ℝ) := fun n ↦
        ⟨fun x : X ↦ max 0 (1 - (n : ℝ) * Metric.infDist x F), by fun_prop⟩
      have hφn_bound : ∀ (n : ℕ) (x : X), ‖φn n x * h x‖ ≤ ‖h x‖ := by
        intro n x
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        have h0 : 0 ≤ φn n x := le_max_left 0 _
        have h1 : φn n x ≤ 1 := by
          refine max_le zero_le_one ?_
          have : 0 ≤ (n : ℝ) * Metric.infDist x F :=
            mul_nonneg (Nat.cast_nonneg n) Metric.infDist_nonneg
          linarith
        rw [abs_of_nonneg h0]
        exact mul_le_of_le_one_left (abs_nonneg _) h1
      have hφn_lim : ∀ x : X, Filter.Tendsto (fun n : ℕ ↦ φn n x * h x) Filter.atTop
          (𝓝 (F.indicator h x)) := by
        intro x
        by_cases hxF : x ∈ F
        · have hdist0 : Metric.infDist x F = 0 := Metric.infDist_zero_of_mem hxF
          have heq : (fun n : ℕ ↦ φn n x * h x) = fun _ ↦ F.indicator h x := by
            ext n
            simp [φn, hdist0, Set.indicator_of_mem hxF]
          rw [heq]
          exact tendsto_const_nhds
        · have hdist_pos : 0 < Metric.infDist x F :=
            (hF.notMem_iff_infDist_pos hF_nonempty).mp hxF
          rw [Set.indicator_of_notMem hxF]
          obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / Metric.infDist x F)
          have hev : ∀ᶠ n : ℕ in Filter.atTop, φn n x * h x = 0 := by
            filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
            have hn_gt : 1 / Metric.infDist x F < (n : ℝ) :=
              lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hn)
            have hmul_gt : 1 < (n : ℝ) * Metric.infDist x F :=
              (div_lt_iff₀ hdist_pos).mp hn_gt
            have hmax0 : φn n x = 0 := max_eq_left (by linarith)
            simp [hmax0]
          exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
      have htendsto := tendsto_integral_of_dominated_convergence (fun x : X ↦ ‖h x‖)
        (fun n ↦ (hh.bdd_mul (c := 1) (φn n).continuous.aestronglyMeasurable
          (Filter.Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
            exact max_le zero_le_one (by
              have : 0 ≤ (n : ℝ) * Metric.infDist x F :=
                mul_nonneg (Nat.cast_nonneg n) Metric.infDist_nonneg
              linarith))).aestronglyMeasurable)
        hh.norm
        (fun n ↦ Filter.Eventually.of_forall (hφn_bound n))
        (Filter.Eventually.of_forall hφn_lim)
      have horth' : ∀ n : ℕ, ∫ x : X, φn n x * h x ∂μ = 0 := by
        intro n
        have heq : (fun x : X ↦ φn n x * h x) = fun x : X ↦ h x * φn n x :=
          funext fun x ↦ mul_comm _ _
        rw [heq, horth]
      simp_rw [horth'] at htendsto
      rw [integral_indicator hF.measurableSet] at htendsto
      exact tendsto_nhds_unique htendsto tendsto_const_nhds
  -- Extend from closed sets to all Borel measurable sets via Dynkin's `π`-`λ` theorem
  have hmeas : ∀ E : Set X, MeasurableSet E → ∫ x in E, h x ∂μ = 0 := by
    intro E hE
    have hgen : ‹MeasurableSpace X› =
        MeasurableSpace.generateFrom {F : Set X | IsClosed F} :=
      BorelSpace.measurable_eq.trans (borel_eq_generateFrom_isClosed (α := X))
    refine MeasurableSpace.induction_on_inter
      (C := fun E _ ↦ ∫ x in E, h x ∂μ = 0)
      (s := {F : Set X | IsClosed F})
      hgen
      (fun F₁ hF₁ F₂ hF₂ _ ↦ hF₁.inter hF₂)
      (by simp)
      (fun F hF ↦ hclosed F hF)
      (fun E hEm ihE ↦ ?_)
      (fun f hdisj hfm ihf ↦ ?_)
      E hE
    · rw [setIntegral_compl hEm hh, ihE, sub_zero]
      have h1 : ∫ x : X, h x ∂μ = ∫ x : X, h x * (1 : C(X, ℝ)) x ∂μ := by simp
      rw [h1, horth 1]
    · rw [integral_iUnion hfm hdisj hh.integrableOn]
      simp [ihf]
  -- Conclude `h =ᵐ[μ] 0` from vanishing set integrals on `{0 < h'}` and `{h' < 0}`
  let h' : X → ℝ := hh.aestronglyMeasurable.mk h
  have hh'_meas : Measurable h' := hh.aestronglyMeasurable.measurable_mk
  have h_ae_h' : h =ᵐ[μ] h' := hh.aestronglyMeasurable.ae_eq_mk
  have hh'_int : Integrable h' μ := hh.congr h_ae_h'
  have hmeas' : ∀ E : Set X, MeasurableSet E → ∫ x in E, h' x ∂μ = 0 := by
    intro E hE
    rw [← setIntegral_congr_ae hE (h_ae_h'.mono fun _ hx _ ↦ hx)]
    exact hmeas E hE
  have hpos_ae : ∀ᵐ x ∂μ, h' x ≤ 0 := by
    have hE : MeasurableSet {x : X | 0 < h' x} := measurableSet_lt measurable_const hh'_meas
    have hint0 : ∫ x in {x : X | 0 < h' x}, h' x ∂μ = 0 := hmeas' _ hE
    have hnonneg : 0 ≤ᵐ[μ.restrict {x : X | 0 < h' x}] h' := by
      change ∀ᵐ x ∂μ.restrict {x : X | 0 < h' x}, 0 ≤ h' x
      rw [ae_restrict_iff' hE]
      exact Filter.Eventually.of_forall fun _ hx ↦ le_of_lt hx
    rw [integral_eq_zero_iff_of_nonneg_ae hnonneg hh'_int.integrableOn] at hint0
    change ∀ᵐ x ∂μ.restrict {x : X | 0 < h' x}, h' x = 0 at hint0
    rw [ae_restrict_iff' hE] at hint0
    filter_upwards [hint0] with x hx
    by_contra hgt
    push Not at hgt
    linarith [hx hgt]
  have hneg_ae : ∀ᵐ x ∂μ, 0 ≤ h' x := by
    have hE : MeasurableSet {x : X | h' x < 0} := measurableSet_lt hh'_meas measurable_const
    have hint0 : ∫ x in {x : X | h' x < 0}, (-h' x) ∂μ = 0 := by
      rw [integral_neg, hmeas' _ hE, neg_zero]
    have hnonneg : 0 ≤ᵐ[μ.restrict {x : X | h' x < 0}] (-h') := by
      change ∀ᵐ x ∂μ.restrict {x : X | h' x < 0}, 0 ≤ -h' x
      rw [ae_restrict_iff' hE]
      exact Filter.Eventually.of_forall fun _ hx ↦ neg_nonneg.mpr (le_of_lt hx)
    change ∫ x in {x : X | h' x < 0}, (-h') x ∂μ = 0 at hint0
    rw [integral_eq_zero_iff_of_nonneg_ae hnonneg hh'_int.neg.integrableOn] at hint0
    change ∀ᵐ x ∂μ.restrict {x : X | h' x < 0}, -h' x = 0 at hint0
    rw [ae_restrict_iff' hE] at hint0
    filter_upwards [hint0] with x hx
    by_contra hlt
    push Not at hlt
    have := hx hlt
    simp only [neg_eq_zero] at this
    linarith
  filter_upwards [h_ae_h', hpos_ae, hneg_ae] with x hxeq h1 h2
  rw [hxeq]
  exact le_antisymm h1 h2

/-- **Sphere Moment Completeness Theorem**: if `g : ∂B(0, R) → ℂ` (`N ≥ 2`) is integrable with
respect to `sphereSurfaceMeasure N R` and `∫_S g(y) ⟨v, y⟩^m dS(y) = 0` for every unit vector
`v ∈ 𝕊^{N-1}` and every `m ∈ ℕ`, then `g =ᵐ[sphereSurfaceMeasure N R] 0`. -/
theorem ae_eq_zero_of_forall_sphere_moment_eq_zero {N : ℕ} (hN : 2 ≤ N) (R : ℝ)
    {g : sphere (0 : Euc N) R → ℂ} (hg : Integrable g (sphereSurfaceMeasure N R))
    (hmom : ∀ v : Euc N, ‖v‖ = 1 → ∀ m : ℕ,
      ∫ y : sphere (0 : Euc N) R, g y * ((⟪v, (y : Euc N)⟫_ℝ : ℝ) : ℂ) ^ m
        ∂sphereSurfaceMeasure N R = 0) :
    g =ᵐ[sphereSurfaceMeasure N R] 0 := by
  have hre : (fun y ↦ (g y).re) =ᵐ[sphereSurfaceMeasure N R] 0 := by
    refine ae_eq_zero_of_forall_continuousMap_real_integral_eq_zero hg.re fun φ ↦ ?_
    have h0 := congrArg Complex.re (integral_mul_continuousMap_eq_zero hN R hg hmom φ)
    change Complex.reCLM (∫ y : sphere (0 : Euc N) R, g y * ((φ y : ℝ) : ℂ)
      ∂sphereSurfaceMeasure N R) = 0 at h0
    rw [← Complex.reCLM.integral_comp_comm (integrable_mul_ofReal_continuousMap hg φ)] at h0
    simpa using h0
  have him : (fun y ↦ (g y).im) =ᵐ[sphereSurfaceMeasure N R] 0 := by
    refine ae_eq_zero_of_forall_continuousMap_real_integral_eq_zero hg.im fun φ ↦ ?_
    have h0 := congrArg Complex.im (integral_mul_continuousMap_eq_zero hN R hg hmom φ)
    change Complex.imCLM (∫ y : sphere (0 : Euc N) R, g y * ((φ y : ℝ) : ℂ)
      ∂sphereSurfaceMeasure N R) = 0 at h0
    rw [← Complex.imCLM.integral_comp_comm (integrable_mul_ofReal_continuousMap hg φ)] at h0
    simpa using h0
  filter_upwards [hre, him] with y hyre hyim
  exact Complex.ext hyre hyim

end Papers.arxiv_2305_00250
