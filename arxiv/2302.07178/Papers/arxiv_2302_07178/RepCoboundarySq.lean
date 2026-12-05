module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shanshan Liu, Liangyun Chen, "Deformations
   and abelian extensions of compatible pre-Lie algebras", arXiv:2302.07178,
   https://arxiv.org/abs/2302.07178v1, DOI: https://doi.org/10.1016/j.geomphys.2024.105335.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07178.FinTripleSum

/-!
# Nilpotency of the Pre-Lie Representation Coboundary Operator

This module proves that the pre-Lie representation coboundary operator squares to zero
(`preLieRepCoboundary_comp_self : ∂_{π + ρ + μ}^{p+1} ∘ₗ ∂_{π + ρ + μ}^p = 0`) whenever
`(g, mul)` is a left-symmetric algebra and `(V, ρ, μ)` is a left-symmetric representation over
an arbitrary commutative ring `R`.

## Main declarations

- `Papers.arxiv_2302_07178.preLieRepCoboundary_comp_self`.

## Source correspondence

- `main.tex`, Section 4.1 (`lines 906–925`):
  - Differential property `∂_{π + ρ + μ}^2 = 0`: `preLieRepCoboundary_comp_self`.
-/

public section

namespace Papers.arxiv_2302_07178

section CoboundarySq
variable {R g V : Type*} [CommRing R] [AddCommGroup g] [Module R g]
  [AddCommGroup V] [Module R V]

private lemma succAbove_eq_ite {n : ℕ} (p : Fin (n + 1)) (k : Fin n) :
    (p.succAbove k : ℕ) = if (k : ℕ) < (p : ℕ) then (k : ℕ) else (k : ℕ) + 1 := by
  by_cases h : k.castSucc < p
  · have hlt : (k : ℕ) < (p : ℕ) := Fin.lt_def.mp h
    simp only [hlt, ↓reduceIte]
    rw [Fin.succAbove_of_castSucc_lt p k h, Fin.val_castSucc]
  · have h' : ¬(k : ℕ) < (p : ℕ) := fun hlt ↦ h (Fin.lt_def.mpr hlt)
    simp only [h', ↓reduceIte]
    rw [Fin.succAbove_of_le_castSucc p k (not_lt.mp h), Fin.val_succ]

private lemma removeTwoIdx_val {p : ℕ} (a b : Fin (p + 2)) (hab : a < b) (k : Fin p) :
    (removeTwoIdx a b hab k : ℕ) =
      let k1 := if (k : ℕ) < (b : ℕ) - 1 then (k : ℕ) else (k : ℕ) + 1
      if k1 < (a : ℕ) then k1 else k1 + 1 := by
  rw [removeTwoIdx_apply, succAbove_eq_ite, succAbove_eq_ite]

private def removeTwoInv {p : ℕ} (i j : Fin (p + 2)) (hij : i < j)
    (x : Fin (p + 2)) (hxi : x ≠ i) (hxj : x ≠ j) : Fin p :=
  let j' : Fin (p + 1) := ⟨(j : ℕ) - 1, by have := Fin.lt_def.mp hij; omega⟩
  have hj' : i.succAbove j' = j := by
    have hij' : (i : ℕ) ≤ j'.1 := by have := Fin.lt_def.mp hij; dsimp [j']; omega
    rw [Fin.succAbove_of_le_castSucc i j' (Fin.le_def.mpr hij')]
    ext; simp [j']; have := Fin.lt_def.mp hij; omega
  have h1 : predAboveOfNe i x hxi ≠ j' :=
    fun h ↦ hxj (by rw [← hj', ← h, succAbove_predAboveOfNe hxi])
  predAboveOfNe j' (predAboveOfNe i x hxi) h1

private lemma removeTwoIdx_removeTwoInv {p : ℕ} (i j : Fin (p + 2)) (hij : i < j)
    (x : Fin (p + 2)) (hxi : x ≠ i) (hxj : x ≠ j) :
    removeTwoIdx i j hij (removeTwoInv i j hij x hxi hxj) = x := by
  dsimp only [removeTwoIdx_apply, removeTwoInv]
  rw [succAbove_predAboveOfNe, succAbove_predAboveOfNe]

private lemma removeTwoInv_removeTwoIdx {p : ℕ} (i j : Fin (p + 2)) (hij : i < j)
    (r : Fin p) (h1 : removeTwoIdx i j hij r ≠ i) (h2 : removeTwoIdx i j hij r ≠ j) :
    removeTwoInv i j hij (removeTwoIdx i j hij r) h1 h2 = r :=
  (removeTwoIdx_strictMono i j hij).injective (removeTwoIdx_removeTwoInv i j hij _ h1 h2)

private lemma removeTwoInv_val {p : ℕ} (a b : Fin (p + 2)) (hab : a < b)
    (r : Fin p) (w : Fin (p + 2)) (hwa : a ≠ w) (hwb : b ≠ w)
    (hw : removeTwoIdx a b hab r = w) :
    (r : ℕ) = (w : ℕ) - (if (a : ℕ) < (w : ℕ) then 1 else 0) -
      (if (b : ℕ) < (w : ℕ) then 1 else 0) := by
  have hab_lt : (a : ℕ) < (b : ℕ) := Fin.lt_def.mp hab
  have hwa' : (a : ℕ) ≠ (w : ℕ) := Fin.val_ne_of_ne hwa
  have hwb' : (b : ℕ) ≠ (w : ℕ) := Fin.val_ne_of_ne hwb
  have hv := congrArg Fin.val hw
  rw [removeTwoIdx_val] at hv; dsimp only at hv
  by_cases h1 : (r : ℕ) < (b : ℕ) - 1 <;> simp only [h1, ↓reduceIte] at hv <;>
    split_ifs at hv ⊢ <;> omega

private lemma coboundarySq_term44_jacobi {mul : g →ₗ[R] g →ₗ[R] g}
    (hmul : LinearMap.IsLeftSymmetric mul) {p' : ℕ} (f : PreLie.PreLieCochain R g V (p' + 2))
    (xs : Fin (p' + 4) → g) (z : g) :
    (∑ i : Fin (p' + 4), ∑ j : Fin (p' + 4),
      if hij : i < j then
        ∑ r : Fin (p' + 2),
          ((-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) * (-1 : ℤ) ^ ((r : ℕ) + 1)) •
            f.apply (Fin.cons (LinearMap.commBracket mul
                (LinearMap.commBracket mul (xs i) (xs j))
                ((removeTwo xs i j hij) r))
              (fun m ↦ (removeTwo xs i j hij) (Fin.succAbove r m))) z
      else 0) = 0 := by
  let T3 := {t : Fin (p' + 4) × Fin (p' + 4) × Fin (p' + 4) //
    t.1 < t.2.1 ∧ t.2.1 < t.2.2}
  let remT3 : T3 → (Fin (p' + 1) → g) := fun ⟨⟨a, b, c⟩, hab, _⟩ ↦
    xs ∘ (removeTwoIdx a b hab) ∘
      (Fin.succAbove ((Finset.univ.filter (fun r : Fin (p' + 2) ↦
        removeTwoIdx a b hab r = c)).toList.headD 0))
  have hremT3_eq : ∀ (u v : Fin (p' + 4)) (huv : u < v) (r : Fin (p' + 2))
      (a b c : Fin (p' + 4)) (hab : a < b) (hbc : b < c),
      ({u, v, removeTwoIdx u v huv r} : Set (Fin (p' + 4))) = {a, b, c} →
        (fun m ↦ (removeTwo xs u v huv) (r.succAbove m)) =
          remT3 ⟨(a, b, c), hab, hbc⟩ := by
    intro u v huv r a b c hab hbc hset
    obtain ⟨rc, hrc⟩ := (Set.ext_iff.mp (range_removeTwoIdx a b hab) c).mpr
      (Set.mem_ofPred_eq.mpr ⟨(hab.trans hbc).ne', hbc.ne'⟩)
    have hfilt : (Finset.univ.filter fun q : Fin (p' + 2) ↦
        removeTwoIdx a b hab q = c) = {rc} := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hq ↦ (removeTwoIdx_strictMono a b hab).injective (hq.trans hrc.symm),
        fun h ↦ h ▸ hrc⟩
    let f₁ : Fin (p' + 1) → Fin (p' + 4) := fun m ↦ removeTwoIdx u v huv (r.succAbove m)
    let f₂ : Fin (p' + 1) → Fin (p' + 4) := fun m ↦ removeTwoIdx a b hab (rc.succAbove m)
    have hf₁ : StrictMono f₁ :=
      (removeTwoIdx_strictMono u v huv).comp (Fin.strictMono_succAbove r)
    have hf₂ : StrictMono f₂ :=
      (removeTwoIdx_strictMono a b hab).comp (Fin.strictMono_succAbove rc)
    have hrng : Set.range f₁ = Set.range f₂ := by
      have hr1 : Set.range f₁ =
          {x : Fin (p' + 4) | x ∉ ({u, v, removeTwoIdx u v huv r} : Set (Fin (p' + 4)))} := by
        ext x; simp only [f₁, Set.mem_range, Set.mem_ofPred_eq,
          Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨hxu, hxv, hxr⟩ ↦ ?_⟩
        · obtain ⟨hu', hv'⟩ := Set.mem_ofPred_eq.mp
            ((Set.ext_iff.mp (range_removeTwoIdx u v huv) x).mp ⟨r.succAbove m, hm⟩)
          exact ⟨hu', hv', fun hxr ↦ Fin.succAbove_ne r m
            ((removeTwoIdx_strictMono u v huv).injective (hm.trans hxr))⟩
        · obtain ⟨q, hq⟩ := (Set.ext_iff.mp (range_removeTwoIdx u v huv) x).mpr
            (Set.mem_ofPred_eq.mpr ⟨hxu, hxv⟩)
          have hqr : q ≠ r := fun hqr ↦ hxr (hq.symm.trans (hqr ▸ rfl))
          exact ⟨predAboveOfNe r q hqr, by rw [succAbove_predAboveOfNe hqr, hq]⟩
      have hr2 : Set.range f₂ =
          {x : Fin (p' + 4) | x ∉ ({a, b, c} : Set (Fin (p' + 4)))} := by
        ext x; simp only [f₂, Set.mem_range, Set.mem_ofPred_eq,
          Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨hxa, hxb, hxc⟩ ↦ ?_⟩
        · obtain ⟨ha', hb'⟩ := Set.mem_ofPred_eq.mp
            ((Set.ext_iff.mp (range_removeTwoIdx a b hab) x).mp ⟨rc.succAbove m, hm⟩)
          exact ⟨ha', hb', fun hxc ↦ Fin.succAbove_ne rc m
            ((removeTwoIdx_strictMono a b hab).injective (hm.trans (hxc.trans hrc.symm)))⟩
        · obtain ⟨q, hq⟩ := (Set.ext_iff.mp (range_removeTwoIdx a b hab) x).mpr
            (Set.mem_ofPred_eq.mpr ⟨hxa, hxb⟩)
          have hqr : q ≠ rc := fun hqr ↦ hxc (hq.symm.trans (hqr ▸ hrc))
          exact ⟨predAboveOfNe rc q hqr, by rw [succAbove_predAboveOfNe hqr, hq]⟩
      rw [hr1, hr2, hset]
    ext m; dsimp only [remT3, Function.comp_apply]; rw [hfilt]
    simp only [Finset.toList_singleton, List.headD_cons]
    exact congrArg xs (congrFun ((hf₁.range_inj_of_wellFoundedLT hf₂).mp hrng) m)
  let S3 := Σ uv : {uv : Fin (p' + 4) × Fin (p' + 4) // uv.1 < uv.2}, Fin (p' + 2)
  let eT3 : T3 ⊕ T3 ⊕ T3 ≃ S3 :=
    { toFun := fun s ↦ match s with
        | Sum.inl ⟨⟨a, b, c⟩, hab, _⟩ =>
          ⟨⟨(a, b), hab⟩, ⟨(c : ℕ) - 2, by have := c.isLt; omega⟩⟩
        | Sum.inr (Sum.inl ⟨⟨a, b, c⟩, hab, hbc⟩) =>
          ⟨⟨(b, c), hbc⟩, ⟨(a : ℕ), by
            dsimp only at hab hbc
            have := Fin.lt_def.mp hab; have := Fin.lt_def.mp hbc
            have := c.isLt; omega⟩⟩
        | Sum.inr (Sum.inr ⟨⟨a, b, c⟩, hab, hbc⟩) =>
          ⟨⟨(a, c), hab.trans hbc⟩, ⟨(b : ℕ) - 1, by
            dsimp only at hab hbc
            have := Fin.lt_def.mp hab; have := Fin.lt_def.mp hbc
            have := c.isLt; omega⟩⟩
      invFun := fun ⟨⟨⟨u, v⟩, huv⟩, r⟩ ↦
        let w := removeTwoIdx u v huv r
        have hw_ne := Set.mem_ofPred_eq.mp
          ((Set.ext_iff.mp (range_removeTwoIdx u v huv) _).mp ⟨r, rfl⟩)
        if h1 : w < u then Sum.inr (Sum.inl ⟨⟨w, u, v⟩, h1, huv⟩)
        else if h2 : v < w then Sum.inl ⟨⟨u, v, w⟩, huv, h2⟩
        else Sum.inr (Sum.inr ⟨⟨u, w, v⟩,
          lt_of_le_of_ne (not_lt.mp h1) hw_ne.1.symm,
          lt_of_le_of_ne (not_lt.mp h2) hw_ne.2⟩)
      left_inv := fun s ↦ by
        rcases s with ⟨⟨a, b, c⟩, hab, hbc⟩ | ⟨⟨a, b, c⟩, hab, hbc⟩ |
            ⟨⟨a, b, c⟩, hab, hbc⟩
        · dsimp only at hab hbc
          have h1v := Fin.lt_def.mp hab; have h2v := Fin.lt_def.mp hbc; have hclt := c.isLt
          have hw : removeTwoIdx a b hab ⟨(c : ℕ) - 2, by omega⟩ = c := by
            apply Fin.ext; rw [removeTwoIdx_val]; dsimp only; split_ifs <;> omega
          have h1 : ¬c < a := not_lt.mpr (hab.trans hbc).le
          dsimp only; simp only [hw, h1, hbc, ↓reduceDIte]
        · dsimp only at hab hbc
          have h1v := Fin.lt_def.mp hab; have h2v := Fin.lt_def.mp hbc; have hclt := c.isLt
          have hw : removeTwoIdx b c hbc ⟨(a : ℕ), by omega⟩ = a := by
            apply Fin.ext; rw [removeTwoIdx_val]; dsimp only; split_ifs <;> omega
          dsimp only; simp only [hw, hab, ↓reduceDIte]
        · dsimp only at hab hbc
          have h1v := Fin.lt_def.mp hab; have h2v := Fin.lt_def.mp hbc; have hclt := c.isLt
          have hw : removeTwoIdx a c (hab.trans hbc) ⟨(b : ℕ) - 1, by omega⟩ = b := by
            apply Fin.ext; rw [removeTwoIdx_val]; dsimp only; split_ifs <;> omega
          have h1 : ¬b < a := not_lt.mpr hab.le
          have h2 : ¬c < b := not_lt.mpr hbc.le
          dsimp only; simp only [hw, h1, h2, ↓reduceDIte]
      right_inv := fun ⟨⟨⟨u, v⟩, huv⟩, r⟩ ↦ by
        dsimp only at huv ⊢; split_ifs with h1 h2
        · have huvv := Fin.lt_def.mp huv; have h1v := Fin.lt_def.mp h1; have hrlt := r.isLt
          refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
          dsimp only
          rw [removeTwoIdx_val] at h1v ⊢; dsimp only at h1v ⊢; split_ifs at h1v ⊢ <;> omega
        · have huvv := Fin.lt_def.mp huv; have h2v := Fin.lt_def.mp h2; have hrlt := r.isLt
          refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
          dsimp only
          rw [removeTwoIdx_val] at h2v ⊢; dsimp only at h2v ⊢; split_ifs at h2v ⊢ <;> omega
        · have huvv := Fin.lt_def.mp huv; have hrlt := r.isLt
          have h1v : ¬(removeTwoIdx u v huv r : ℕ) < (u : ℕ) := fun h ↦ h1 (Fin.lt_def.mpr h)
          have h2v : ¬(v : ℕ) < (removeTwoIdx u v huv r : ℕ) := fun h ↦ h2 (Fin.lt_def.mpr h)
          refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
          dsimp only
          rw [removeTwoIdx_val] at h1v h2v ⊢
          dsimp only at h1v h2v ⊢; split_ifs at h1v h2v ⊢ <;> omega }
  have hsig := (Fintype.sum_sigma (fun y : S3 ↦
    ((-1 : ℤ) ^ ((y.1.1.1 : ℕ) + (y.1.1.2 : ℕ)) * (-1 : ℤ) ^ ((y.2 : ℕ) + 1)) •
      f.apply (Fin.cons (LinearMap.commBracket mul
          (LinearMap.commBracket mul (xs y.1.1.1) (xs y.1.1.2))
          ((removeTwo xs y.1.1.1 y.1.1.2 y.1.2) y.2))
        (fun m ↦ (removeTwo xs y.1.1.1 y.1.1.2 y.1.2) (Fin.succAbove y.2 m))) z)).symm
  rw [sum_lt_dite_eq_subtype, hsig]
  have hreidx :
      (∑ y : S3,
        ((-1 : ℤ) ^ ((y.1.1.1 : ℕ) + (y.1.1.2 : ℕ)) * (-1 : ℤ) ^ ((y.2 : ℕ) + 1)) •
          f.apply (Fin.cons (LinearMap.commBracket mul
              (LinearMap.commBracket mul (xs y.1.1.1) (xs y.1.1.2))
              ((removeTwo xs y.1.1.1 y.1.1.2 y.1.2) y.2))
            (fun m ↦ (removeTwo xs y.1.1.1 y.1.1.2 y.1.2) (Fin.succAbove y.2 m))) z) =
      ∑ s : T3 ⊕ T3 ⊕ T3,
        ((-1 : ℤ) ^ (((eT3 s).1.1.1 : ℕ) + ((eT3 s).1.1.2 : ℕ)) *
          (-1 : ℤ) ^ (((eT3 s).2 : ℕ) + 1)) •
          f.apply (Fin.cons (LinearMap.commBracket mul
              (LinearMap.commBracket mul (xs (eT3 s).1.1.1) (xs (eT3 s).1.1.2))
              ((removeTwo xs (eT3 s).1.1.1 (eT3 s).1.1.2 (eT3 s).1.2) (eT3 s).2))
            (fun m ↦ (removeTwo xs (eT3 s).1.1.1 (eT3 s).1.1.2 (eT3 s).1.2)
              (Fin.succAbove (eT3 s).2 m))) z :=
    (Equiv.sum_comp eT3 _).symm
  rw [hreidx]
  simp only [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  rcases t with ⟨⟨a, b, c⟩, hab, hbc⟩
  dsimp only at hab hbc
  have h1v := Fin.lt_def.mp hab; have h2v := Fin.lt_def.mp hbc; have hclt := c.isLt
  have hwc : removeTwoIdx a b hab ⟨(c : ℕ) - 2, by omega⟩ = c := by
    apply Fin.ext; rw [removeTwoIdx_val]; dsimp only; split_ifs <;> omega
  have hwa : removeTwoIdx b c hbc ⟨(a : ℕ), by omega⟩ = a := by
    apply Fin.ext; rw [removeTwoIdx_val]; dsimp only; split_ifs <;> omega
  have hwb : removeTwoIdx a c (hab.trans hbc) ⟨(b : ℕ) - 1, by omega⟩ = b := by
    apply Fin.ext; rw [removeTwoIdx_val]; dsimp only; split_ifs <;> omega
  have hr1 := hremT3_eq a b hab ⟨(c : ℕ) - 2, by omega⟩ a b c hab hbc (by rw [hwc])
  have hr2 := hremT3_eq b c hbc ⟨(a : ℕ), by omega⟩ a b c hab hbc
    (by rw [hwa]; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
  have hr3 := hremT3_eq a c (hab.trans hbc) ⟨(b : ℕ) - 1, by omega⟩ a b c hab hbc
    (by rw [hwb]; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
  dsimp only [eT3, Equiv.coe_fn_mk]
  have hrem_idx : ∀ (u v : Fin (p' + 4)) (huv : u < v) (r : Fin (p' + 2)),
      removeTwo xs u v huv r = xs (removeTwoIdx u v huv r) := fun _ _ _ _ ↦ rfl
  simp only [hrem_idx] at hr1 hr2 hr3 ⊢
  rw [hwc, hwa, hwb, hr1, hr2, hr3]
  have hs_c : (-1 : ℤ) ^ ((a : ℕ) + (b : ℕ)) * (-1 : ℤ) ^ ((c : ℕ) - 2 + 1) =
      -((-1 : ℤ) ^ ((a : ℕ) + (b : ℕ) + (c : ℕ))) := by
    have hc : (c : ℕ) = ((c : ℕ) - 2 + 1) + 1 := by omega
    conv_rhs => rw [hc]
    simp only [pow_add, pow_one]; ring
  have hs_a : (-1 : ℤ) ^ ((b : ℕ) + (c : ℕ)) * (-1 : ℤ) ^ ((a : ℕ) + 1) =
      -((-1 : ℤ) ^ ((a : ℕ) + (b : ℕ) + (c : ℕ))) := by
    simp only [pow_add, pow_one]; ring
  have hs_b : (-1 : ℤ) ^ ((a : ℕ) + (c : ℕ)) * (-1 : ℤ) ^ ((b : ℕ) - 1 + 1) =
      (-1 : ℤ) ^ ((a : ℕ) + (b : ℕ) + (c : ℕ)) := by
    have hb : (b : ℕ) - 1 + 1 = (b : ℕ) := by omega
    rw [hb]; simp only [pow_add]; ring
  rw [hs_c, hs_a, hs_b, neg_zsmul, neg_zsmul, ← add_assoc, ← neg_add, ← smul_add,
    ← sub_eq_neg_add, ← smul_sub, ← f.apply_cons_add]
  have hli := hmul.isLieAdmissible (xs a) (xs b) (xs c)
  rw [LinearMap.cyclicSum_apply] at hli
  rw [LinearMap.commBracket_swap mul (xs c) (xs a), map_neg,
    LinearMap.commBracket_swap mul (xs b) (LinearMap.commBracket mul (xs a) (xs c)),
    neg_neg,
    LinearMap.commBracket_swap mul (xs a) (LinearMap.commBracket mul (xs b) (xs c)),
    LinearMap.commBracket_swap mul (xs c) (LinearMap.commBracket mul (xs a) (xs b))] at hli
  have hzero :
      LinearMap.commBracket mul (LinearMap.commBracket mul (xs a) (xs c)) (xs b) -
        (LinearMap.commBracket mul (LinearMap.commBracket mul (xs a) (xs b)) (xs c) +
          LinearMap.commBracket mul (LinearMap.commBracket mul (xs b) (xs c)) (xs a)) = 0 := by
    calc LinearMap.commBracket mul (LinearMap.commBracket mul (xs a) (xs c)) (xs b) -
          (LinearMap.commBracket mul (LinearMap.commBracket mul (xs a) (xs b)) (xs c) +
            LinearMap.commBracket mul (LinearMap.commBracket mul (xs b) (xs c)) (xs a))
        = -LinearMap.commBracket mul (LinearMap.commBracket mul (xs b) (xs c)) (xs a) +
            LinearMap.commBracket mul (LinearMap.commBracket mul (xs a) (xs c)) (xs b) +
            -LinearMap.commBracket mul (LinearMap.commBracket mul (xs a) (xs b)) (xs c) := by
          abel
      _ = 0 := hli
  have hsub :
      f.apply (Fin.cons (LinearMap.commBracket mul
          (LinearMap.commBracket mul (xs a) (xs c)) (xs b))
        (remT3 ⟨(a, b, c), hab, hbc⟩)) z -
        f.apply (Fin.cons (LinearMap.commBracket mul (LinearMap.commBracket mul (xs a) (xs b))
            (xs c) + LinearMap.commBracket mul (LinearMap.commBracket mul (xs b) (xs c)) (xs a))
          (remT3 ⟨(a, b, c), hab, hbc⟩)) z = 0 := by
    rw [sub_eq_add_neg, ← neg_one_smul R, ← f.apply_cons_smul, ← f.apply_cons_add,
      neg_one_smul, ← sub_eq_add_neg, hzero,
      f.map_coord_zero (0 : Fin (p' + 2)) (Fin.cons_zero _ _) z]
  rw [hsub, smul_zero]

private lemma termQ_subst_congr {mul : g →ₗ[R] g →ₗ[R] g} {p' : ℕ}
    (f : PreLie.PreLieCochain R g V (p' + 2)) (xs : Fin (p' + 4) → g) (z : g)
    (u v : Fin (p' + 4)) (huv : u < v)
    {r₁ r₁' r₂ r₂' : Fin (p' + 2)} (hr : r₁' < r₂') (hr0 : r₁ < r₂)
    (h1 : r₁' = r₁) (h2 : r₂' = r₂)
    {w y : g} (hw : w = (removeTwo xs u v huv) r₁) (hy : y = (removeTwo xs u v huv) r₂) :
    ((-1 : ℤ) ^ ((u : ℕ) + (v : ℕ)) * (-1 : ℤ) ^ ((r₁' : ℕ) + (r₂' : ℕ))) •
      f.apply (Fin.cons (LinearMap.commBracket mul w y)
        (Fin.cons (LinearMap.commBracket mul (xs u) (xs v))
          (removeTwo (removeTwo xs u v huv) r₁' r₂' hr))) z =
    ((-1 : ℤ) ^ ((u : ℕ) + (v : ℕ)) * (-1 : ℤ) ^ ((r₁ : ℕ) + (r₂ : ℕ))) •
      f.apply (Fin.cons (LinearMap.commBracket mul
          ((removeTwo xs u v huv) r₁) ((removeTwo xs u v huv) r₂))
        (Fin.cons (LinearMap.commBracket mul (xs u) (xs v))
          (removeTwo (removeTwo xs u v huv) r₁ r₂ hr0))) z := by
  subst h1 h2 hw hy; rfl

private abbrev Pair4Q (p' : ℕ) : Type :=
  {q : (Fin (p' + 4) × Fin (p' + 4)) × (Fin (p' + 4) × Fin (p' + 4)) //
    q.1.1 < q.1.2 ∧ q.2.1 < q.2.2 ∧
    q.1.1 ≠ q.2.1 ∧ q.1.1 ≠ q.2.2 ∧ q.1.2 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2}

private abbrev Pair4Qlt (p' : ℕ) : Type :=
  {q : Pair4Q p' // q.1.1.1 < q.1.2.1}

private def pair4Equiv (p' : ℕ) : Pair4Qlt p' ⊕ Pair4Qlt p' ≃ Pair4Q p' where
  toFun := Sum.elim (fun q ↦ q.1)
    (fun ⟨⟨⟨⟨u, v⟩, ⟨w, y⟩⟩, huv, hwy, huw, huy, hvw, hvy⟩, _⟩ ↦
      ⟨((w, y), (u, v)), hwy, huv, huw.symm, hvw.symm, huy.symm, hvy.symm⟩)
  invFun := fun ⟨⟨⟨u, v⟩, ⟨w, y⟩⟩, huv, hwy, huw, huy, hvw, hvy⟩ ↦
    if h : u < w then
      Sum.inl ⟨⟨((u, v), (w, y)), huv, hwy, huw, huy, hvw, hvy⟩, h⟩
    else
      Sum.inr ⟨⟨((w, y), (u, v)), hwy, huv, huw.symm, hvw.symm, huy.symm, hvy.symm⟩,
        lt_of_le_of_ne (not_lt.mp h) huw.symm⟩
  left_inv := fun s ↦ by
    rcases s with ⟨⟨⟨⟨u, v⟩, ⟨w, y⟩⟩, huv, hwy, huw, huy, hvw, hvy⟩, hq⟩ |
        ⟨⟨⟨⟨u, v⟩, ⟨w, y⟩⟩, huv, hwy, huw, huy, hvw, hvy⟩, hq⟩
    · dsimp only at hq ⊢; simp only [Sum.elim_inl, hq, ↓reduceDIte]
    · dsimp only at hq ⊢
      have hnot : ¬w < u := not_lt.mpr hq.le
      simp only [Sum.elim_inr, hnot, ↓reduceDIte]
  right_inv := fun ⟨⟨⟨u, v⟩, ⟨w, y⟩⟩, huv, hwy, huw, huy, hvw, hvy⟩ ↦ by
    dsimp only; split_ifs <;> rfl

private def pair4Term {mul : g →ₗ[R] g →ₗ[R] g} {p' : ℕ}
    (f : PreLie.PreLieCochain R g V (p' + 2)) (xs : Fin (p' + 4) → g) (z : g)
    (q : Pair4Q p') : V :=
  let u := q.1.1.1; let v := q.1.1.2; let w := q.1.2.1; let y := q.1.2.2
  let huv := q.2.1; let hwy := q.2.2.1
  let huw := q.2.2.2.1; let huy := q.2.2.2.2.1
  let hvw := q.2.2.2.2.2.1; let hvy := q.2.2.2.2.2.2
  let r₁ := removeTwoInv u v huv w huw.symm hvw.symm
  let r₂ := removeTwoInv u v huv y huy.symm hvy.symm
  have hr12 : r₁ < r₂ := (removeTwoIdx_strictMono u v huv).lt_iff_lt.mp (by
    dsimp only [r₁, r₂]
    rw [removeTwoIdx_removeTwoInv, removeTwoIdx_removeTwoInv]; exact hwy)
  ((-1 : ℤ) ^ ((u : ℕ) + (v : ℕ)) * (-1 : ℤ) ^ ((r₁ : ℕ) + (r₂ : ℕ))) •
    f.apply (Fin.cons (LinearMap.commBracket mul (xs w) (xs y))
      (Fin.cons (LinearMap.commBracket mul (xs u) (xs v))
        (removeTwo (removeTwo xs u v huv) r₁ r₂ hr12))) z

private lemma pair4_sum_eq_sum_Q {mul : g →ₗ[R] g →ₗ[R] g} {p' : ℕ}
    (f : PreLie.PreLieCochain R g V (p' + 2)) (xs : Fin (p' + 4) → g) (z : g) :
    (∑ i : Fin (p' + 4), ∑ j : Fin (p' + 4),
      if hij : i < j then
        ∑ r₁ : Fin (p' + 2), ∑ r₂ : Fin (p' + 2),
          if hr12 : r₁ < r₂ then
            ((-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) * (-1 : ℤ) ^ ((r₁ : ℕ) + (r₂ : ℕ))) •
              f.apply (Fin.cons (LinearMap.commBracket mul
                  ((removeTwo xs i j hij) r₁)
                  ((removeTwo xs i j hij) r₂))
                (Fin.cons (LinearMap.commBracket mul (xs i) (xs j))
                  (removeTwo (removeTwo xs i j hij) r₁ r₂ hr12))) z
          else 0
      else 0) = ∑ q : Pair4Q p', pair4Term (mul := mul) f xs z q := by
  simp_rw [sum_lt_dite_eq_subtype]
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij
    (fun x ↦ (⟨((x.1.1.1, x.1.1.2),
      (removeTwoIdx x.1.1.1 x.1.1.2 x.1.2 x.2.1.1,
       removeTwoIdx x.1.1.1 x.1.1.2 x.1.2 x.2.1.2)),
      ⟨x.1.2,
       removeTwoIdx_strictMono x.1.1.1 x.1.1.2 x.1.2 x.2.2,
       (Set.mem_ofPred_eq.mp ((Set.ext_iff.mp
          (range_removeTwoIdx x.1.1.1 x.1.1.2 x.1.2) _).mp ⟨x.2.1.1, rfl⟩)).1.symm,
       (Set.mem_ofPred_eq.mp ((Set.ext_iff.mp
          (range_removeTwoIdx x.1.1.1 x.1.1.2 x.1.2) _).mp ⟨x.2.1.2, rfl⟩)).1.symm,
       (Set.mem_ofPred_eq.mp ((Set.ext_iff.mp
          (range_removeTwoIdx x.1.1.1 x.1.1.2 x.1.2) _).mp ⟨x.2.1.1, rfl⟩)).2.symm,
       (Set.mem_ofPred_eq.mp ((Set.ext_iff.mp
          (range_removeTwoIdx x.1.1.1 x.1.1.2 x.1.2) _).mp ⟨x.2.1.2, rfl⟩)).2.symm⟩⟩ : Pair4Q p'))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun x₁ _ x₂ _ h ↦ by
      rcases x₁ with ⟨⟨⟨u₁, v₁⟩, huv₁⟩, ⟨⟨r₁₁, r₂₁⟩, hr₁⟩⟩
      rcases x₂ with ⟨⟨⟨u₂, v₂⟩, huv₂⟩, ⟨⟨r₁₂, r₂₂⟩, hr₂⟩⟩
      have h' := Subtype.ext_iff.mp h
      dsimp only at h'
      obtain ⟨huv, hwy⟩ := Prod.mk.inj h'
      obtain ⟨hu, hv⟩ := Prod.mk.inj huv; subst hu hv
      obtain ⟨hw, hy⟩ := Prod.mk.inj hwy
      have hr₁_eq := (removeTwoIdx_strictMono u₁ v₁ huv₁).injective hw
      have hr₂_eq := (removeTwoIdx_strictMono u₁ v₁ huv₁).injective hy
      subst hr₁_eq hr₂_eq; rfl)
    (fun ⟨⟨⟨u, v⟩, ⟨w, y⟩⟩, huv, hwy, huw, huy, hvw, hvy⟩ _ ↦ by
      obtain ⟨r₁, hr₁⟩ := (Set.ext_iff.mp (range_removeTwoIdx u v huv) w).mpr
        (Set.mem_ofPred_eq.mpr ⟨huw.symm, hvw.symm⟩)
      obtain ⟨r₂, hr₂⟩ := (Set.ext_iff.mp (range_removeTwoIdx u v huv) y).mpr
        (Set.mem_ofPred_eq.mpr ⟨huy.symm, hvy.symm⟩)
      have hr12 : r₁ < r₂ := (removeTwoIdx_strictMono u v huv).lt_iff_lt.mp
        (by rw [hr₁, hr₂]; exact hwy)
      exact ⟨⟨⟨(u, v), huv⟩, ⟨(r₁, r₂), hr12⟩⟩, Finset.mem_univ _,
        Subtype.ext (Prod.ext rfl (Prod.ext hr₁ hr₂))⟩)
    (fun x _ ↦ by
      rcases x with ⟨⟨⟨u, v⟩, huv⟩, ⟨⟨r₁, r₂⟩, hr12⟩⟩
      exact (termQ_subst_congr f xs z u v huv _ hr12
        (removeTwoInv_removeTwoIdx u v huv r₁ _ _)
        (removeTwoInv_removeTwoIdx u v huv r₂ _ _) rfl rfl).symm)

private lemma pair4_cancel {mul : g →ₗ[R] g →ₗ[R] g} {p' : ℕ}
    (f : PreLie.PreLieCochain R g V (p' + 2)) (xs : Fin (p' + 4) → g) (z : g)
    (q : Pair4Qlt p') :
    pair4Term (mul := mul) f xs z (pair4Equiv p' (Sum.inl q)) +
      pair4Term (mul := mul) f xs z (pair4Equiv p' (Sum.inr q)) = 0 := by
  rcases q with ⟨⟨⟨⟨u, v⟩, ⟨w, y⟩⟩, huv, hwy, huw, huy, hvw, hvy⟩, huw_lt⟩
  dsimp only [pair4Equiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, pair4Term]
  let r₁ := removeTwoInv u v huv w huw.symm hvw.symm
  let r₂ := removeTwoInv u v huv y huy.symm hvy.symm
  let s₁ := removeTwoInv w y hwy u huw huy
  let s₂ := removeTwoInv w y hwy v hvw hvy
  have hr₁_spec : removeTwoIdx u v huv r₁ = w := removeTwoIdx_removeTwoInv u v huv w _ _
  have hr₂_spec : removeTwoIdx u v huv r₂ = y := removeTwoIdx_removeTwoInv u v huv y _ _
  have hs₁_spec : removeTwoIdx w y hwy s₁ = u := removeTwoIdx_removeTwoInv w y hwy u _ _
  have hs₂_spec : removeTwoIdx w y hwy s₂ = v := removeTwoIdx_removeTwoInv w y hwy v _ _
  have hr12 : r₁ < r₂ := (removeTwoIdx_strictMono u v huv).lt_iff_lt.mp
    (by rw [hr₁_spec, hr₂_spec]; exact hwy)
  have hs12 : s₁ < s₂ := (removeTwoIdx_strictMono w y hwy).lt_iff_lt.mp
    (by rw [hs₁_spec, hs₂_spec]; exact huv)
  have hrem4 : removeTwo (removeTwo xs w y hwy) s₁ s₂ hs12 =
      removeTwo (removeTwo xs u v huv) r₁ r₂ hr12 := by
    let f₁ : Fin p' → Fin (p' + 4) :=
      fun m ↦ removeTwoIdx w y hwy (removeTwoIdx s₁ s₂ hs12 m)
    let f₂ : Fin p' → Fin (p' + 4) :=
      fun m ↦ removeTwoIdx u v huv (removeTwoIdx r₁ r₂ hr12 m)
    have hf₁ : StrictMono f₁ :=
      (removeTwoIdx_strictMono w y hwy).comp (removeTwoIdx_strictMono s₁ s₂ hs12)
    have hf₂ : StrictMono f₂ :=
      (removeTwoIdx_strictMono u v huv).comp (removeTwoIdx_strictMono r₁ r₂ hr12)
    have hrng : Set.range f₁ = Set.range f₂ := by
      have hr1 : Set.range f₁ =
          {x : Fin (p' + 4) | x ≠ u ∧ x ≠ v ∧ x ≠ w ∧ x ≠ y} := by
        ext x; simp only [f₁, Set.mem_range, Set.mem_ofPred_eq]
        refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨hx1, hx2, hx3, hx4⟩ ↦ ?_⟩
        · obtain ⟨hxw, hxy⟩ := Set.mem_ofPred_eq.mp
            ((Set.ext_iff.mp (range_removeTwoIdx w y hwy) x).mp ⟨_, hm⟩)
          obtain ⟨hs1, hs2⟩ := Set.mem_ofPred_eq.mp
            ((Set.ext_iff.mp (range_removeTwoIdx s₁ s₂ hs12) _).mp ⟨m, rfl⟩)
          exact ⟨fun hxu ↦
              hs1 ((removeTwoIdx_strictMono w y hwy).injective
                (hm.trans (hxu.trans hs₁_spec.symm))),
            fun hxv ↦
              hs2 ((removeTwoIdx_strictMono w y hwy).injective
                (hm.trans (hxv.trans hs₂_spec.symm))),
            hxw, hxy⟩
        · obtain ⟨a, ha⟩ := (Set.ext_iff.mp (range_removeTwoIdx w y hwy) x).mpr
            (Set.mem_ofPred_eq.mpr ⟨hx3, hx4⟩)
          have has1 : a ≠ s₁ := fun h ↦ hx1 (ha.symm.trans (h ▸ hs₁_spec))
          have has2 : a ≠ s₂ := fun h ↦ hx2 (ha.symm.trans (h ▸ hs₂_spec))
          obtain ⟨m, hm⟩ := (Set.ext_iff.mp (range_removeTwoIdx s₁ s₂ hs12) a).mpr
            (Set.mem_ofPred_eq.mpr ⟨has1, has2⟩)
          exact ⟨m, by rw [hm, ha]⟩
      have hr2 : Set.range f₂ =
          {x : Fin (p' + 4) | x ≠ u ∧ x ≠ v ∧ x ≠ w ∧ x ≠ y} := by
        ext x; simp only [f₂, Set.mem_range, Set.mem_ofPred_eq]
        refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨hx1, hx2, hx3, hx4⟩ ↦ ?_⟩
        · obtain ⟨hxu, hxv⟩ := Set.mem_ofPred_eq.mp
            ((Set.ext_iff.mp (range_removeTwoIdx u v huv) x).mp ⟨_, hm⟩)
          obtain ⟨hr1', hr2'⟩ := Set.mem_ofPred_eq.mp
            ((Set.ext_iff.mp (range_removeTwoIdx r₁ r₂ hr12) _).mp ⟨m, rfl⟩)
          exact ⟨hxu, hxv,
            fun hxw ↦
              hr1' ((removeTwoIdx_strictMono u v huv).injective
                (hm.trans (hxw.trans hr₁_spec.symm))),
            fun hxy ↦
              hr2' ((removeTwoIdx_strictMono u v huv).injective
                (hm.trans (hxy.trans hr₂_spec.symm)))⟩
        · obtain ⟨a, ha⟩ := (Set.ext_iff.mp (range_removeTwoIdx u v huv) x).mpr
            (Set.mem_ofPred_eq.mpr ⟨hx1, hx2⟩)
          have har1 : a ≠ r₁ := fun h ↦ hx3 (ha.symm.trans (h ▸ hr₁_spec))
          have har2 : a ≠ r₂ := fun h ↦ hx4 (ha.symm.trans (h ▸ hr₂_spec))
          obtain ⟨m, hm⟩ := (Set.ext_iff.mp (range_removeTwoIdx r₁ r₂ hr12) a).mpr
            (Set.mem_ofPred_eq.mpr ⟨har1, har2⟩)
          exact ⟨m, by rw [hm, ha]⟩
      rw [hr1, hr2]
    ext m; exact congrArg xs (congrFun ((hf₁.range_inj_of_wellFoundedLT hf₂).mp hrng) m)
  have hswap_arg :
      f.apply (Fin.cons (LinearMap.commBracket mul (xs u) (xs v))
        (Fin.cons (LinearMap.commBracket mul (xs w) (xs y))
          (removeTwo (removeTwo xs w y hwy) s₁ s₂ hs12))) z =
      -(f.apply (Fin.cons (LinearMap.commBracket mul (xs w) (xs y))
        (Fin.cons (LinearMap.commBracket mul (xs u) (xs v))
          (removeTwo (removeTwo xs u v huv) r₁ r₂ hr12))) z) := by
    rw [hrem4]
    have hs := f.map_swap (Fin.cons (LinearMap.commBracket mul (xs w) (xs y))
      (Fin.cons (LinearMap.commBracket mul (xs u) (xs v))
        (removeTwo (removeTwo xs u v huv) r₁ r₂ hr12))) (Fin.zero_ne_one) z
    have hcomp : (Fin.cons (α := fun _ ↦ g) (LinearMap.commBracket mul (xs w) (xs y))
        (Fin.cons (LinearMap.commBracket mul (xs u) (xs v))
          (removeTwo (removeTwo xs u v huv) r₁ r₂ hr12))) ∘
        Equiv.swap (0 : Fin (p' + 2)) 1 =
        Fin.cons (LinearMap.commBracket mul (xs u) (xs v))
          (Fin.cons (LinearMap.commBracket mul (xs w) (xs y))
            (removeTwo (removeTwo xs u v huv) r₁ r₂ hr12)) := by
      ext k; refine Fin.cases ?_ (fun k' ↦ ?_) k
      · simp
      · refine Fin.cases ?_ (fun m ↦ ?_) k'
        · simp
        · have hm0 : m.succ.succ ≠ (0 : Fin (p' + 2)) := Fin.succ_ne_zero _
          have hm1 : m.succ.succ ≠ (1 : Fin (p' + 2)) := by simp [Fin.ext_iff]
          simp [Equiv.swap_apply_of_ne_of_ne hm0 hm1]
    rwa [hcomp] at hs
  have hsign_eq :
      (-1 : ℤ) ^ ((w : ℕ) + (y : ℕ)) * (-1 : ℤ) ^ ((s₁ : ℕ) + (s₂ : ℕ)) =
        (-1 : ℤ) ^ ((u : ℕ) + (v : ℕ)) * (-1 : ℤ) ^ ((r₁ : ℕ) + (r₂ : ℕ)) := by
    have hr₁v := removeTwoInv_val u v huv r₁ w huw hvw hr₁_spec
    have hr₂v := removeTwoInv_val u v huv r₂ y huy hvy hr₂_spec
    have hs₁v := removeTwoInv_val w y hwy s₁ u huw.symm huy.symm hs₁_spec
    have hs₂v := removeTwoInv_val w y hwy s₂ v hvw.symm hvy.symm hs₂_spec
    have huv_lt := Fin.lt_def.mp huv
    have hwy_lt := Fin.lt_def.mp hwy
    have huw_ne := Fin.val_ne_of_ne huw
    have huy_ne := Fin.val_ne_of_ne huy
    have hvw_ne := Fin.val_ne_of_ne hvw
    have hvy_ne := Fin.val_ne_of_ne hvy
    have hsub_le : ∀ a b c : ℕ, a < b → a ≠ c → b ≠ c →
        (if a < c then 1 else 0) + (if b < c then 1 else 0) ≤ c := by
      intro a b c hab hac hbc; split_ifs <;> omega
    have hpair_one : ∀ a b : ℕ, a ≠ b →
        (if a < b then 1 else 0) + (if b < a then 1 else 0) = 1 := by
      intro a b hab; split_ifs <;> omega
    have hle_w := hsub_le u v w huv_lt huw_ne hvw_ne
    have hle_y := hsub_le u v y huv_lt huy_ne hvy_ne
    have hle_u := hsub_le w y u hwy_lt huw_ne.symm huy_ne.symm
    have hle_v := hsub_le w y v hwy_lt hvw_ne.symm hvy_ne.symm
    have hp_uw := hpair_one u w huw_ne
    have hp_vw := hpair_one v w hvw_ne
    have hp_uy := hpair_one u y huy_ne
    have hp_vy := hpair_one v y hvy_ne
    have heven : ((u : ℕ) + (v : ℕ) + ((r₁ : ℕ) + (r₂ : ℕ))) +
        ((w : ℕ) + (y : ℕ) + ((s₁ : ℕ) + (s₂ : ℕ))) =
        2 * ((u : ℕ) + (v : ℕ) + (w : ℕ) + (y : ℕ) - 2) := by omega
    have h1 : ((-1 : ℤ) ^ ((u : ℕ) + (v : ℕ)) * (-1 : ℤ) ^ ((r₁ : ℕ) + (r₂ : ℕ))) *
        ((-1 : ℤ) ^ ((w : ℕ) + (y : ℕ)) * (-1 : ℤ) ^ ((s₁ : ℕ) + (s₂ : ℕ))) = 1 := by
      rw [← pow_add, ← pow_add, ← pow_add, heven, pow_mul]; simp
    have h2 : ((-1 : ℤ) ^ ((u : ℕ) + (v : ℕ)) * (-1 : ℤ) ^ ((r₁ : ℕ) + (r₂ : ℕ))) *
        ((-1 : ℤ) ^ ((u : ℕ) + (v : ℕ)) * (-1 : ℤ) ^ ((r₁ : ℕ) + (r₂ : ℕ))) = 1 := by
      rw [← pow_add, ← pow_add, ← two_mul, pow_mul]; simp
    exact mul_left_cancel₀ (by positivity : ((-1 : ℤ) ^ ((u : ℕ) + (v : ℕ)) *
      (-1 : ℤ) ^ ((r₁ : ℕ) + (r₂ : ℕ))) ≠ 0) (h1.trans h2.symm)
  rw [hswap_arg, hsign_eq, smul_neg, add_neg_cancel]

private lemma coboundarySq_term44_pair4 {mul : g →ₗ[R] g →ₗ[R] g} {p' : ℕ}
    (f : PreLie.PreLieCochain R g V (p' + 2)) (xs : Fin (p' + 4) → g) (z : g) :
    (∑ i : Fin (p' + 4), ∑ j : Fin (p' + 4),
      if hij : i < j then
        ∑ r₁ : Fin (p' + 2), ∑ r₂ : Fin (p' + 2),
          if hr12 : r₁ < r₂ then
            ((-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) * (-1 : ℤ) ^ ((r₁ : ℕ) + (r₂ : ℕ))) •
              f.apply (Fin.cons (LinearMap.commBracket mul
                  ((removeTwo xs i j hij) r₁)
                  ((removeTwo xs i j hij) r₂))
                (Fin.cons (LinearMap.commBracket mul (xs i) (xs j))
                  (removeTwo (removeTwo xs i j hij) r₁ r₂ hr12))) z
          else 0
      else 0) = 0 := by
  rw [pair4_sum_eq_sum_Q f xs z, ← Equiv.sum_comp (pair4Equiv p'), Fintype.sum_sum_type,
    ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun q _ ↦ pair4_cancel f xs z q

private lemma coboundarySq_term44_succ {mul : g →ₗ[R] g →ₗ[R] g}
    (hmul : LinearMap.IsLeftSymmetric mul) {p' : ℕ} (f : PreLie.PreLieCochain R g V (p' + 2))
    (xs : Fin (p' + 4) → g) (z : g) :
    (∑ i : Fin (p' + 4), ∑ j : Fin (p' + 4),
      if hij : i < j then
        ∑ a : Fin (p' + 3), ∑ b : Fin (p' + 3),
          if hab : a < b then
            ((-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) * (-1 : ℤ) ^ ((a : ℕ) + (b : ℕ))) •
              f.apply (Fin.cons (LinearMap.commBracket mul
                  ((Fin.cons (α := fun _ ↦ g) (LinearMap.commBracket mul (xs i) (xs j))
                    (removeTwo xs i j hij)) a)
                  ((Fin.cons (α := fun _ ↦ g) (LinearMap.commBracket mul (xs i) (xs j))
                    (removeTwo xs i j hij)) b))
                (removeTwo (Fin.cons (α := fun _ ↦ g)
                  (LinearMap.commBracket mul (xs i) (xs j))
                  (removeTwo xs i j hij)) a b hab)) z
          else 0
      else 0) = 0 := by
  have hdite_add : ∀ {P : Prop} [Decidable P] (A B : P → V),
      (if h : P then A h + B h else 0) =
        (if h : P then A h else 0) + (if h : P then B h else 0) :=
    fun A B ↦ by split_ifs <;> simp
  have hsplit_ab : ∀ (i j : Fin (p' + 4)) (hij : i < j),
      (∑ a : Fin (p' + 3), ∑ b : Fin (p' + 3),
        if hab : a < b then
          ((-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) * (-1 : ℤ) ^ ((a : ℕ) + (b : ℕ))) •
            f.apply (Fin.cons (LinearMap.commBracket mul
                ((Fin.cons (α := fun _ ↦ g) (LinearMap.commBracket mul (xs i) (xs j))
                  (removeTwo xs i j hij)) a)
                ((Fin.cons (α := fun _ ↦ g) (LinearMap.commBracket mul (xs i) (xs j))
                  (removeTwo xs i j hij)) b))
              (removeTwo (Fin.cons (α := fun _ ↦ g)
                (LinearMap.commBracket mul (xs i) (xs j))
                (removeTwo xs i j hij)) a b hab)) z
        else 0) =
      (∑ r : Fin (p' + 2),
        ((-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) * (-1 : ℤ) ^ ((r : ℕ) + 1)) •
          f.apply (Fin.cons (LinearMap.commBracket mul
              (LinearMap.commBracket mul (xs i) (xs j)) ((removeTwo xs i j hij) r))
            (fun m ↦ (removeTwo xs i j hij) (Fin.succAbove r m))) z) +
      (∑ r₁ : Fin (p' + 2), ∑ r₂ : Fin (p' + 2),
        if hr12 : r₁ < r₂ then
          ((-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) * (-1 : ℤ) ^ ((r₁ : ℕ) + (r₂ : ℕ))) •
            f.apply (Fin.cons (LinearMap.commBracket mul
                ((removeTwo xs i j hij) r₁) ((removeTwo xs i j hij) r₂))
              (Fin.cons (LinearMap.commBracket mul (xs i) (xs j))
                (removeTwo (removeTwo xs i j hij) r₁ r₂ hr12))) z
        else 0) := by
    intro i j hij
    rw [Fin.sum_univ_succ]; congr 1
    · rw [Fin.sum_univ_succ]
      simp only [lt_self_iff_false, ↓reduceDIte, zero_add]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [Fin.succ_pos, ↓reduceDIte]
      have hrem0 : removeTwo (Fin.cons (LinearMap.commBracket mul (xs i) (xs j))
          (removeTwo xs i j hij)) 0 r.succ (Fin.succ_pos r) =
          fun m ↦ (removeTwo xs i j hij) (Fin.succAbove r m) := by
        ext m; simp [removeTwo_apply, Fin.zero_succAbove]
      rw [hrem0]; simp [Fin.val_succ]
    · refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
      rw [Fin.sum_univ_succ]
      simp only [Fin.not_lt_zero, ↓reduceDIte, zero_add]
      refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
      by_cases hr12 : r₁ < r₂
      · have hrs : r₁.succ < r₂.succ := Fin.succ_lt_succ_iff.mpr hr12
        simp only [hr12, hrs, ↓reduceDIte]
        have hremS : removeTwo (Fin.cons (LinearMap.commBracket mul (xs i) (xs j))
            (removeTwo xs i j hij)) r₁.succ r₂.succ hrs =
            Fin.cons (LinearMap.commBracket mul (xs i) (xs j))
              (removeTwo (removeTwo xs i j hij) r₁ r₂ hr12) := by
          have hr2_pos : 0 < (r₂ : ℕ) :=
            Nat.lt_of_le_of_lt (Nat.zero_le _) (Fin.lt_def.mp hr12)
          let r₂' : Fin (p' + 1) := ⟨(r₂ : ℕ) - 1, by omega⟩
          have hr2'_succ : r₂'.succ = r₂ := by ext; simp [r₂']; omega
          have hidx2 : (⟨(r₂.succ : ℕ) - 1, by omega⟩ : Fin (p' + 2)) = r₂'.succ := by
            ext; simp [r₂']; omega
          ext m
          refine Fin.cases ?_ (fun q ↦ ?_) m
          · have h0lt : (0 : Fin (p' + 1)).castSucc < r₂ := by
              rw [Fin.lt_def]; exact hr2_pos
            simp only [removeTwo_apply, Fin.cons_zero]
            have hsa : (⟨(r₂.succ : ℕ) - 1, by omega⟩ : Fin (p' + 2)).succAbove
                (0 : Fin (p' + 1)) = 0 := by
              rw [hidx2, hr2'_succ, Fin.succAbove_of_castSucc_lt r₂ 0 h0lt]; rfl
            rw [hsa, Fin.succ_succAbove_zero, Fin.cons_zero]
          · simp only [removeTwo_apply, Fin.cons_succ]
            rw [hidx2, Fin.succ_succAbove_succ, Fin.succ_succAbove_succ, Fin.cons_succ]
            have hidx2' : (⟨(r₂ : ℕ) - 1, by omega⟩ : Fin (p' + 1)) = r₂' := rfl
            rw [hidx2']; rfl
        rw [hremS]
        have hpow : (r₁.succ : ℕ) + (r₂.succ : ℕ) = (r₁ : ℕ) + (r₂ : ℕ) + 2 := by
          simp; omega
        rw [hpow]; simp [pow_add]
      · have hrs : ¬r₁.succ < r₂.succ := fun h ↦ hr12 (Fin.succ_lt_succ_iff.mp h)
        simp only [hr12, hrs, ↓reduceDIte]
  simp_rw [hsplit_ab, hdite_add, Finset.sum_add_distrib]
  rw [coboundarySq_term44_jacobi hmul f xs z, coboundarySq_term44_pair4 f xs z, add_zero]

theorem preLieRepCoboundary_comp_self {mul : g →ₗ[R] g →ₗ[R] g} {ρ μ : g →ₗ[R] Module.End R V}
    (hmul : LinearMap.IsLeftSymmetric mul) (hrep : LinearMap.IsLeftSymmetricRep mul ρ μ)
    (p : ℕ) :
    (preLieRepCoboundary mul ρ μ (p + 1)).comp (preLieRepCoboundary mul ρ μ p) = 0 := by
  ext f xs z
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, PreLie.PreLieCochain.zero_apply]
  rw [preLieRepCoboundary_apply]
  cases p with
  | zero =>
    have hs1 : (1 : Fin 2).succAbove (0 : Fin 1) = 0 := by decide
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one, add_zero, zero_add,
      Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul,
      preLieRepCoboundary_apply, Fin.succAbove_zero, hs1, lt_self_iff_false, Fin.zero_lt_one,
      Fin.not_lt_zero, ↓reduceDIte, Fin.cons_zero, LinearMap.commBracket_apply, map_sub,
      LinearMap.sub_apply]
    have hbr := hrep.map_commBracket_apply (xs 0) (xs 1) (f.apply Fin.elim0 z)
    have hmu0 := hrep.mu_comp_mu_apply (xs 0) z (f.apply Fin.elim0 (xs 1))
    have hmu1 := hrep.mu_comp_mu_apply (xs 1) z (f.apply Fin.elim0 (xs 0))
    have hassoc := hmul (xs 0) (xs 1) z
    simp only [LinearMap.commBracket_apply, LinearMap.sub_apply, LinearMap.mulAssociator_apply,
      map_sub] at hbr hmu0 hmu1 hassoc
    have heq0 : (fun j : Fin 0 ↦ xs j.succ.succ) = Fin.elim0 :=
      Subsingleton.elim _ _
    have heq1 : (fun j : Fin 0 ↦ xs ((1 : Fin 2).succAbove j.succ)) = Fin.elim0 :=
      Subsingleton.elim _ _
    have heq01 : (fun j : Fin 0 ↦
        (Fin.cons (α := fun _ ↦ g) (mul (xs 0) (xs 1) - mul (xs 1) (xs 0))
          (removeTwo xs 0 1 Fin.zero_lt_one)) j.succ) = Fin.elim0 :=
      Subsingleton.elim _ _
    rw [heq0, heq1, heq01]
    have hc1 := sub_eq_zero.mpr hbr
    have hc2 := sub_eq_zero.mpr hmu0
    have hc3 := sub_eq_zero.mpr hmu1
    have hc4 := congrArg (f.toAlt Fin.elim0) (sub_eq_zero.mpr hassoc)
    simp only [map_sub, map_zero] at hc4
    simp only [PreLie.PreLieCochain.apply_def, map_add, map_sub] at hc1 hc2 hc3 hc4 ⊢
    have hcomb := congrArg₂ (· + ·)
      (congrArg₂ (· - ·) (congrArg₂ (· - ·) hc2 hc1) hc3) hc4
    rw [sub_zero, sub_zero, add_zero] at hcomb
    refine Eq.trans ?_ hcomb
    abel
  | succ p' =>
    have h3_1 := triple_outer_inner_eq (fun a b c rem ↦
      ρ (xs a) (f.apply (Fin.cons (LinearMap.commBracket mul (xs b) (xs c)) rem) z)) xs
    have h3_2 := triple_outer_inner_eq (fun a b c rem ↦
      μ z (f.apply (Fin.cons (LinearMap.commBracket mul (xs b) (xs c)) rem) (xs a))) xs
    have h3_3 := triple_outer_inner_eq (fun a b c rem ↦
      f.apply (Fin.cons (LinearMap.commBracket mul (xs b) (xs c)) rem) (mul (xs a) z)) xs
    have h2_all :
        (∑ i : Fin (p' + 3), ∑ k : Fin (p' + 2),
          ((-1 : ℤ) ^ (i : ℕ) * (-1 : ℤ) ^ (k : ℕ)) •
            (ρ (xs i) (ρ (xs (Fin.succAbove i k))
                (f.apply (fun m ↦ xs (Fin.succAbove i (Fin.succAbove k m))) z)) +
              ρ (xs i) (μ z (f.apply (fun m ↦ xs (Fin.succAbove i (Fin.succAbove k m)))
                (xs (Fin.succAbove i k)))) -
              ρ (xs i) (f.apply (fun m ↦ xs (Fin.succAbove i (Fin.succAbove k m)))
                (mul (xs (Fin.succAbove i k)) z)) +
              μ z (ρ (xs (Fin.succAbove i k))
                (f.apply (fun m ↦ xs (Fin.succAbove i (Fin.succAbove k m))) (xs i))) +
              μ z (μ (xs i) (f.apply (fun m ↦ xs (Fin.succAbove i (Fin.succAbove k m)))
                (xs (Fin.succAbove i k)))) -
              μ z (f.apply (fun m ↦ xs (Fin.succAbove i (Fin.succAbove k m)))
                (mul (xs (Fin.succAbove i k)) (xs i))) -
              ρ (xs (Fin.succAbove i k))
                (f.apply (fun m ↦ xs (Fin.succAbove i (Fin.succAbove k m))) (mul (xs i) z)) -
              μ (mul (xs i) z) (f.apply (fun m ↦ xs (Fin.succAbove i (Fin.succAbove k m)))
                (xs (Fin.succAbove i k))) +
              f.apply (fun m ↦ xs (Fin.succAbove i (Fin.succAbove k m)))
                (mul (xs (Fin.succAbove i k)) (mul (xs i) z)))) +
        (∑ i : Fin (p' + 3), ∑ j : Fin (p' + 3),
          if hij : i < j then
            (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) •
              (ρ (LinearMap.commBracket mul (xs i) (xs j))
                  (f.apply (removeTwo xs i j hij) z) +
                μ z (f.apply (removeTwo xs i j hij)
                  (LinearMap.commBracket mul (xs i) (xs j))) -
                f.apply (removeTwo xs i j hij)
                  (mul (LinearMap.commBracket mul (xs i) (xs j)) z))
          else 0) = 0 := by
      rw [sum_del1_eq_offdiag (G := fun i k j ↦
        ((-1 : ℤ) ^ (i : ℕ) * (-1 : ℤ) ^ (k : ℕ)) •
          (ρ (xs i) (ρ (xs j)
              (f.apply (fun m ↦ xs (Fin.succAbove i (Fin.succAbove k m))) z)) +
            ρ (xs i) (μ z
              (f.apply (fun m ↦ xs (Fin.succAbove i (Fin.succAbove k m))) (xs j))) -
            ρ (xs i) (f.apply (fun m ↦ xs (Fin.succAbove i (Fin.succAbove k m))) (mul (xs j) z)) +
            μ z (ρ (xs j)
              (f.apply (fun m ↦ xs (Fin.succAbove i (Fin.succAbove k m))) (xs i))) +
            μ z (μ (xs i)
              (f.apply (fun m ↦ xs (Fin.succAbove i (Fin.succAbove k m))) (xs j))) -
            μ z (f.apply (fun m ↦ xs (Fin.succAbove i (Fin.succAbove k m))) (mul (xs j) (xs i))) -
            ρ (xs j) (f.apply (fun m ↦ xs (Fin.succAbove i (Fin.succAbove k m))) (mul (xs i) z)) -
            μ (mul (xs i) z)
              (f.apply (fun m ↦ xs (Fin.succAbove i (Fin.succAbove k m))) (xs j)) +
            f.apply (fun m ↦ xs (Fin.succAbove i (Fin.succAbove k m)))
              (mul (xs j) (mul (xs i) z)))),
        sum_fin_offdiag_eq_lt, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hij : i < j
      · simp only [hij, ↓reduceDIte]
        obtain ⟨hrem1, hrem2⟩ := del_del_lt_eq_removeTwo xs i j hij
        obtain ⟨hp1, hp2⟩ := predAbove_lt_eq i j hij
        rw [hp1, hp2, hrem1, hrem2]
        have hs1 : (-1 : ℤ) ^ (i : ℕ) * (-1 : ℤ) ^ ((j : ℕ) - 1) =
            -((-1 : ℤ) ^ ((i : ℕ) + (j : ℕ))) := by
          have hj' : (j : ℕ) = ((j : ℕ) - 1) + 1 := by omega
          conv_rhs => rw [hj']
          simp only [pow_add, pow_one]; ring
        have hs2 : (-1 : ℤ) ^ (j : ℕ) * (-1 : ℤ) ^ (i : ℕ) =
            (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) := by rw [mul_comm, ← pow_add]
        simp only [hs1, hs2, neg_zsmul]
        rw [← smul_neg, ← smul_add, ← smul_add]
        have hinner :
            -(ρ (xs i) (ρ (xs j) (f.apply (removeTwo xs i j hij) z)) +
                ρ (xs i) (μ z (f.apply (removeTwo xs i j hij) (xs j))) -
                ρ (xs i) (f.apply (removeTwo xs i j hij) (mul (xs j) z)) +
                μ z (ρ (xs j) (f.apply (removeTwo xs i j hij) (xs i))) +
                μ z (μ (xs i) (f.apply (removeTwo xs i j hij) (xs j))) -
                μ z (f.apply (removeTwo xs i j hij) (mul (xs j) (xs i))) -
                ρ (xs j) (f.apply (removeTwo xs i j hij) (mul (xs i) z)) -
                μ (mul (xs i) z) (f.apply (removeTwo xs i j hij) (xs j)) +
                f.apply (removeTwo xs i j hij) (mul (xs j) (mul (xs i) z))) +
              (ρ (xs j) (ρ (xs i) (f.apply (removeTwo xs i j hij) z)) +
                ρ (xs j) (μ z (f.apply (removeTwo xs i j hij) (xs i))) -
                ρ (xs j) (f.apply (removeTwo xs i j hij) (mul (xs i) z)) +
                μ z (ρ (xs i) (f.apply (removeTwo xs i j hij) (xs j))) +
                μ z (μ (xs j) (f.apply (removeTwo xs i j hij) (xs i))) -
                μ z (f.apply (removeTwo xs i j hij) (mul (xs i) (xs j))) -
                ρ (xs i) (f.apply (removeTwo xs i j hij) (mul (xs j) z)) -
                μ (mul (xs j) z) (f.apply (removeTwo xs i j hij) (xs i)) +
                f.apply (removeTwo xs i j hij) (mul (xs i) (mul (xs j) z))) +
              (ρ (LinearMap.commBracket mul (xs i) (xs j)) (f.apply (removeTwo xs i j hij) z) +
                μ z (f.apply (removeTwo xs i j hij) (LinearMap.commBracket mul (xs i) (xs j))) -
                f.apply (removeTwo xs i j hij)
                  (mul (LinearMap.commBracket mul (xs i) (xs j)) z)) = 0 := by
          have hbr := hrep.map_commBracket_apply (xs i) (xs j)
            (f.apply (removeTwo xs i j hij) z)
          have hmui := hrep.mu_comp_mu_apply (xs i) z (f.apply (removeTwo xs i j hij) (xs j))
          have hmuj := hrep.mu_comp_mu_apply (xs j) z (f.apply (removeTwo xs i j hij) (xs i))
          have hassoc := hmul (xs i) (xs j) z
          simp only [LinearMap.commBracket_apply, LinearMap.sub_apply,
            LinearMap.mulAssociator_apply, map_sub] at hbr hmui hmuj hassoc
          have hc1 := sub_eq_zero.mpr hbr
          have hc2 := sub_eq_zero.mpr hmui
          have hc3 := sub_eq_zero.mpr hmuj
          have hc4 := congrArg (f.toAlt (removeTwo xs i j hij)) (sub_eq_zero.mpr hassoc)
          simp only [map_sub, map_zero] at hc4
          simp only [LinearMap.commBracket_apply, PreLie.PreLieCochain.apply_def,
            map_sub, LinearMap.sub_apply] at hc1 hc2 hc3 hc4 ⊢
          revert hc1 hc2 hc3 hc4
          generalize f.toAlt (removeTwo xs i j hij) = F
          intro hc1 hc2 hc3 hc4
          have hcomb := congrArg₂ (· - ·)
            (congrArg₂ (· + ·) (congrArg₂ (· - ·) hc1 hc2) hc3) hc4
          rw [sub_zero, add_zero, sub_zero] at hcomb
          refine Eq.trans ?_ hcomb
          abel
        rw [hinner, smul_zero]
      · simp only [hij, ↓reduceDIte, add_zero]
    have hdite_add : ∀ {P : Prop} [Decidable P] (A B : P → V),
        (if h : P then A h + B h else 0) =
          (if h : P then A h else 0) + (if h : P then B h else 0) :=
      fun A B ↦ by split_ifs <;> simp
    have hsmul_dite : ∀ {P : Prop} [Decidable P] (c : ℤ) (A : P → V),
        c • (if h : P then A h else 0) = if h : P then c • A h else 0 :=
      fun c A ↦ by split_ifs <;> simp
    have hmap_dite : ∀ {P : Prop} [Decidable P] (L : V →ₗ[R] V) (A : P → V),
        L (if h : P then A h else 0) = if h : P then L (A h) else 0 :=
      fun L A ↦ by split_ifs <;> simp
    have h44 :
        (∑ i : Fin (p' + 3), ∑ j : Fin (p' + 3),
          if hij : i < j then
            ∑ a : Fin (p' + 2), ∑ b : Fin (p' + 2),
              if hab : a < b then
                ((-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) * (-1 : ℤ) ^ ((a : ℕ) + (b : ℕ))) •
                  f.apply (Fin.cons (LinearMap.commBracket mul
                      ((Fin.cons (α := fun _ ↦ g) (LinearMap.commBracket mul (xs i) (xs j))
                        (removeTwo xs i j hij)) a)
                      ((Fin.cons (α := fun _ ↦ g) (LinearMap.commBracket mul (xs i) (xs j))
                        (removeTwo xs i j hij)) b))
                    (removeTwo (Fin.cons (α := fun _ ↦ g)
                      (LinearMap.commBracket mul (xs i) (xs j))
                      (removeTwo xs i j hij)) a b hab)) z
              else 0
          else 0) = 0 := by
      cases p' with
      | zero =>
        have hinner0 : ∀ (i j : Fin 3) (hij : i < j),
            (∑ a : Fin 2, ∑ b : Fin 2,
              if hab : a < b then
                ((-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) * (-1 : ℤ) ^ ((a : ℕ) + (b : ℕ))) •
                  f.apply (Fin.cons (LinearMap.commBracket mul
                      ((Fin.cons (α := fun _ ↦ g) (LinearMap.commBracket mul (xs i) (xs j))
                        (removeTwo xs i j hij)) a)
                      ((Fin.cons (α := fun _ ↦ g) (LinearMap.commBracket mul (xs i) (xs j))
                        (removeTwo xs i j hij)) b))
                    (removeTwo (Fin.cons (α := fun _ ↦ g)
                      (LinearMap.commBracket mul (xs i) (xs j))
                      (removeTwo xs i j hij)) a b hab)) z
              else 0) =
            (-((-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)))) •
              f.apply (Fin.cons (LinearMap.commBracket mul
                  (LinearMap.commBracket mul (xs i) (xs j))
                  (removeTwo xs i j hij 0)) Fin.elim0) z := by
          intro i j hij
          rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
          have h00 : ¬(0 : Fin 2) < 0 := by decide
          have h01 : (0 : Fin 2) < 1 := by decide
          have h10 : ¬(1 : Fin 2) < 0 := by decide
          have h11 : ¬(1 : Fin 2) < 1 := by decide
          simp only [h00, h01, h10, h11, ↓reduceDIte, add_zero, zero_add, Fin.val_zero,
            Fin.val_one, pow_one, mul_neg, mul_one, Fin.cons_zero, Fin.cons_one]
          have he : removeTwo (Fin.cons (α := fun _ ↦ g)
              (LinearMap.commBracket mul (xs i) (xs j)) (removeTwo xs i j hij)) 0 1 h01 =
              Fin.elim0 := Subsingleton.elim _ _
          rw [he]
        have hn00 : ¬(0 : Fin 3) < 0 := by decide
        have h01 : (0 : Fin 3) < 1 := by decide
        have h02 : (0 : Fin 3) < 2 := by decide
        have hn10 : ¬(1 : Fin 3) < 0 := by decide
        have hn11 : ¬(1 : Fin 3) < 1 := by decide
        have h12 : (1 : Fin 3) < 2 := by decide
        have hn20 : ¬(2 : Fin 3) < 0 := by decide
        have hn21 : ¬(2 : Fin 3) < 1 := by decide
        have hn22 : ¬(2 : Fin 3) < 2 := by decide
        change (∑ i : Fin 3, ∑ j : Fin 3,
          if hij : i < j then
            ∑ a : Fin 2, ∑ b : Fin 2,
              if hab : a < b then
                ((-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) * (-1 : ℤ) ^ ((a : ℕ) + (b : ℕ))) •
                  f.apply (Fin.cons (LinearMap.commBracket mul
                      ((Fin.cons (α := fun _ ↦ g) (LinearMap.commBracket mul (xs i) (xs j))
                        (removeTwo xs i j hij)) a)
                      ((Fin.cons (α := fun _ ↦ g) (LinearMap.commBracket mul (xs i) (xs j))
                        (removeTwo xs i j hij)) b))
                    (removeTwo (Fin.cons (α := fun _ ↦ g)
                      (LinearMap.commBracket mul (xs i) (xs j))
                      (removeTwo xs i j hij)) a b hab)) z
              else 0
          else 0) = 0
        simp only [Fin.sum_univ_three, hn00, h01, h02, hn10, hn11, h12, hn20, hn21, hn22,
          ↓reduceDIte, hinner0, add_zero, zero_add]
        have hr01 : removeTwo xs (0 : Fin 3) 1 h01 0 = xs 2 := by
          simp only [removeTwo_apply]; rfl
        have hr02 : removeTwo xs (0 : Fin 3) 2 h02 0 = xs 1 := by
          simp only [removeTwo_apply]; rfl
        have hr12 : removeTwo xs (1 : Fin 3) 2 h12 0 = xs 0 := by
          simp only [removeTwo_apply]; rfl
        have hs01 : -((-1 : ℤ) ^ (((0 : Fin 3) : ℕ) + ((1 : Fin 3) : ℕ))) = 1 := by decide
        have hs02 : -((-1 : ℤ) ^ (((0 : Fin 3) : ℕ) + ((2 : Fin 3) : ℕ))) = -1 := by decide
        have hs12 : -((-1 : ℤ) ^ (((1 : Fin 3) : ℕ) + ((2 : Fin 3) : ℕ))) = 1 := by decide
        rw [hr01, hr02, hr12, hs01, hs02, hs12]
        simp only [one_zsmul, neg_one_zsmul]
        rw [add_right_comm, ← f.apply_cons_add, ← neg_one_smul R, ← f.apply_cons_smul,
          ← f.apply_cons_add, neg_one_smul, ← sub_eq_add_neg]
        have hli := hmul.isLieAdmissible (xs 0) (xs 1) (xs 2)
        rw [LinearMap.cyclicSum_apply] at hli
        rw [LinearMap.commBracket_swap mul (xs 2) (xs 0), map_neg,
          LinearMap.commBracket_swap mul (xs 1) (LinearMap.commBracket mul (xs 0) (xs 2)),
          neg_neg,
          LinearMap.commBracket_swap mul (xs 0) (LinearMap.commBracket mul (xs 1) (xs 2)),
          LinearMap.commBracket_swap mul (xs 2) (LinearMap.commBracket mul (xs 0) (xs 1))] at hli
        have hzero :
            LinearMap.commBracket mul (LinearMap.commBracket mul (xs 0) (xs 1)) (xs 2) +
              LinearMap.commBracket mul (LinearMap.commBracket mul (xs 1) (xs 2)) (xs 0) -
              LinearMap.commBracket mul (LinearMap.commBracket mul (xs 0) (xs 2)) (xs 1) = 0 := by
          calc LinearMap.commBracket mul (LinearMap.commBracket mul (xs 0) (xs 1)) (xs 2) +
                LinearMap.commBracket mul (LinearMap.commBracket mul (xs 1) (xs 2)) (xs 0) -
                LinearMap.commBracket mul (LinearMap.commBracket mul (xs 0) (xs 2)) (xs 1)
              = -(-LinearMap.commBracket mul (LinearMap.commBracket mul (xs 1) (xs 2)) (xs 0) +
                  LinearMap.commBracket mul (LinearMap.commBracket mul (xs 0) (xs 2)) (xs 1) +
                  -LinearMap.commBracket mul (LinearMap.commBracket mul (xs 0) (xs 1)) (xs 2)) := by
                abel
            _ = -0 := congrArg Neg.neg hli
            _ = 0 := neg_zero
        rw [hzero, f.map_coord_zero (0 : Fin 1) (Fin.cons_zero _ _) z]
      | succ p'' => exact coboundarySq_term44_succ hmul f xs z
    simp only [preLieRepCoboundary_apply, map_add, map_sub, map_sum, map_zsmul,
      Finset.smul_sum, smul_add, smul_sub, hmap_dite, hsmul_dite, ← mul_smul]
    have hpow3 : ∀ a b c : ℕ, (-1 : ℤ) ^ (a + b + c) = (-1 : ℤ) ^ a * (-1 : ℤ) ^ (b + c) :=
      fun a b c ↦ by rw [add_assoc, pow_add]
    simp_rw [hpow3] at h3_1 h3_2 h3_3
    have hdite_sub : ∀ {P : Prop} [Decidable P] (A B : P → V),
        (if h : P then A h - B h else 0) =
          (if h : P then A h else 0) - (if h : P then B h else 0) :=
      fun A B ↦ by split_ifs <;> simp
    have hcons_split :
        (∑ i : Fin (p' + 3), ∑ j : Fin (p' + 3),
          if hij : i < j then
            (∑ k : Fin (p' + 2),
                ((-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) * (-1 : ℤ) ^ (k : ℕ)) •
                  ρ ((Fin.cons (α := fun _ ↦ g) (LinearMap.commBracket mul (xs i) (xs j))
                      (removeTwo xs i j hij)) k)
                    (f.apply (fun m ↦ (Fin.cons (α := fun _ ↦ g)
                      (LinearMap.commBracket mul (xs i) (xs j))
                      (removeTwo xs i j hij)) (Fin.succAbove k m)) z)) +
              (∑ k : Fin (p' + 2),
                ((-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) * (-1 : ℤ) ^ (k : ℕ)) •
                  μ z (f.apply (fun m ↦ (Fin.cons (α := fun _ ↦ g)
                      (LinearMap.commBracket mul (xs i) (xs j))
                      (removeTwo xs i j hij)) (Fin.succAbove k m))
                    ((Fin.cons (α := fun _ ↦ g) (LinearMap.commBracket mul (xs i) (xs j))
                      (removeTwo xs i j hij)) k))) -
              (∑ k : Fin (p' + 2),
                ((-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) * (-1 : ℤ) ^ (k : ℕ)) •
                  f.apply (fun m ↦ (Fin.cons (α := fun _ ↦ g)
                      (LinearMap.commBracket mul (xs i) (xs j))
                      (removeTwo xs i j hij)) (Fin.succAbove k m))
                    (mul ((Fin.cons (α := fun _ ↦ g) (LinearMap.commBracket mul (xs i) (xs j))
                      (removeTwo xs i j hij)) k) z))
          else 0) =
        (∑ i : Fin (p' + 3), ∑ j : Fin (p' + 3),
          if hij : i < j then
            (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) •
              (ρ (LinearMap.commBracket mul (xs i) (xs j))
                  (f.apply (removeTwo xs i j hij) z) +
                μ z (f.apply (removeTwo xs i j hij)
                  (LinearMap.commBracket mul (xs i) (xs j))) -
                f.apply (removeTwo xs i j hij)
                  (mul (LinearMap.commBracket mul (xs i) (xs j)) z))
          else 0) +
        ((∑ u : Fin (p' + 3), ∑ v : Fin (p' + 3),
          if huv : u < v then
            ∑ r : Fin (p' + 1),
              ((-1 : ℤ) ^ ((u : ℕ) + (v : ℕ)) * (-1 : ℤ) ^ ((r : ℕ) + 1)) •
                ρ (xs (removeTwoIdx u v huv r))
                  (f.apply (Fin.cons (LinearMap.commBracket mul (xs u) (xs v))
                    (fun m ↦ (removeTwo xs u v huv) (Fin.succAbove r m))) z)
          else 0) +
        (∑ u : Fin (p' + 3), ∑ v : Fin (p' + 3),
          if huv : u < v then
            ∑ r : Fin (p' + 1),
              ((-1 : ℤ) ^ ((u : ℕ) + (v : ℕ)) * (-1 : ℤ) ^ ((r : ℕ) + 1)) •
                μ z (f.apply (Fin.cons (LinearMap.commBracket mul (xs u) (xs v))
                    (fun m ↦ (removeTwo xs u v huv) (Fin.succAbove r m)))
                  (xs (removeTwoIdx u v huv r)))
          else 0) -
        (∑ u : Fin (p' + 3), ∑ v : Fin (p' + 3),
          if huv : u < v then
            ∑ r : Fin (p' + 1),
              ((-1 : ℤ) ^ ((u : ℕ) + (v : ℕ)) * (-1 : ℤ) ^ ((r : ℕ) + 1)) •
                f.apply (Fin.cons (LinearMap.commBracket mul (xs u) (xs v))
                    (fun m ↦ (removeTwo xs u v huv) (Fin.succAbove r m)))
                  (mul (xs (removeTwoIdx u v huv r)) z)
          else 0)) := by
      simp only [← hdite_add, ← hdite_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i < j
      · have hcons_z : ∀ (a : g) (b : Fin (p' + 1) → g),
            (fun m ↦ (Fin.cons (α := fun _ ↦ g) a b) ((0 : Fin (p' + 2)).succAbove m)) = b :=
          fun a b ↦ by ext m; simp [Fin.zero_succAbove]
        have hcons_sa : ∀ (a : g) (b : Fin (p' + 1) → g) (r : Fin (p' + 1)),
            (fun m ↦ (Fin.cons (α := fun _ ↦ g) a b) (r.succ.succAbove m)) =
              Fin.cons a (fun q ↦ b (r.succAbove q)) := fun a b r ↦ by
          ext m; refine Fin.cases ?_ (fun q ↦ ?_) m
          · simp
          · simp [Fin.succ_succAbove_succ]
        have hrem_idx : ∀ r : Fin (p' + 1),
            (removeTwo xs i j hij) r = xs (removeTwoIdx i j hij r) := fun _ ↦ rfl
        simp only [hij, ↓reduceDIte, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one,
          Fin.cons_zero, hcons_z, Fin.cons_succ, hcons_sa, Fin.val_succ, hrem_idx,
          smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        abel
      · simp [hij]
    simp_rw [hdite_add, Finset.sum_add_distrib]
    rw [hcons_split, h44, add_zero]
    have hsum_all := congrArg₂ (· + ·)
      (congrArg₂ (· + ·) h2_all h3_1) (congrArg₂ (· - ·) h3_2 h3_3)
    rw [add_zero, sub_zero, add_zero] at hsum_all
    refine Eq.trans ?_ hsum_all
    simp only [smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      hdite_add, hdite_sub]
    abel


end CoboundarySq

end Papers.arxiv_2302_07178
