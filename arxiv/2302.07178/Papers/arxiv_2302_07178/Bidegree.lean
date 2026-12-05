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

public import Papers.arxiv_2302_07178.HorizontalLift

/-!
# Bidegree Submodules and Structural Isomorphisms

This module formalizes the homogeneous bidegree submodules and structural isomorphisms
from Section 4.1 of Liu and Chen (`arXiv:2302.07178`, `main.tex`, lines `835–839`):

- `bidegreeSubmodule` and `mem_bidegreeSubmodule`;
- `bidegreeNegOneEquiv`: `C^{p+1 | -1}(g ⊕ V, g ⊕ V) ≃ₗ[R] C^{p+1}(g; V)`;
- `bidegreeZeroZeroEquiv`: `C^{0 | 0}(g ⊕ V, g ⊕ V) ≃ₗ[R] (g →ₗ[R] g) × (V →ₗ[R] V)`;
- `bidegreeSuccZeroEquiv`: `C^{k'+1 | 0}(g ⊕ V, g ⊕ V)` decomposition for `k = k' + 1 ≥ 1`.

## Main declarations

- `Papers.arxiv_2302_07178.bidegreeSubmodule`,
  `Papers.arxiv_2302_07178.mem_bidegreeSubmodule`,
  `Papers.arxiv_2302_07178.bidegreeNegOneEquiv`,
  `Papers.arxiv_2302_07178.bidegreeZeroZeroEquiv`,
  `Papers.arxiv_2302_07178.bidegreeSuccZeroEquiv`.

## Source correspondence

- `main.tex`, Section 4.1 (`lines 823–839`):
  - Homogeneous bidegree submodules: `bidegreeSubmodule`, `mem_bidegreeSubmodule`.
  - Bidegree isomorphisms (`lines 835–839`): `bidegreeNegOneEquiv`, `bidegreeZeroZeroEquiv`,
    `bidegreeSuccZeroEquiv`.
-/

public section

namespace Papers.arxiv_2302_07178

/-- `R`-submodule of homogeneous pre-Lie `p`-cochains of bidegree `k | l` on `g × V`. -/
def bidegreeSubmodule (R g V : Type*) [CommRing R] [AddCommGroup g] [Module R g]
    [AddCommGroup V] [Module R V] (p : ℕ) (k l : ℤ) (hkl : k + l = (p : ℤ)) :
    Submodule R (PreLie.PreLieCochain R (g × V) (g × V) p) where
  carrier := {f | HasBidegree f k l}
  add_mem' h₁ h₂ := h₁.add h₂
  zero_mem' := HasBidegree.zero hkl
  smul_mem' c _ h := h.smul c

@[simp, grind =]
theorem mem_bidegreeSubmodule {R g V : Type*} [CommRing R] [AddCommGroup g] [Module R g]
    [AddCommGroup V] [Module R V] {p : ℕ} {k l : ℤ} {hkl : k + l = (p : ℤ)}
    {f : PreLie.PreLieCochain R (g × V) (g × V) p} :
    f ∈ bidegreeSubmodule R g V p k l hkl ↔ HasBidegree f k l := Iff.rfl

section BidegreeIsomorphisms
variable {R g V : Type*} [CommRing R] [AddCommGroup g] [Module R g]
  [AddCommGroup V] [Module R V]

private lemma multilinearMap_update_add_finset {α β : Type*} [AddCommMonoid α]
    [AddCommMonoid β] [Module R α] [Module R β] {p : ℕ}
    (M : MultilinearMap (RingHom.id R) (fun _ : Fin p ↦ α) β) (s : Finset (Fin p)) :
    ∀ a b : Fin p → α,
      M (fun i ↦ if i ∈ s then a i + b i else a i) =
        ∑ t ∈ s.powerset, M (fun i ↦ if i ∈ t then b i else a i) := by
  induction s using Finset.induction_on with
  | empty => intro a b; simp
  | @insert j s' hj ih =>
    intro a b
    let f : Fin p → α := fun i ↦ if i ∈ s' then a i + b i else a i
    have hsplit : (fun i ↦ if i ∈ insert j s' then a i + b i else a i) =
        Function.update f j (a j + b j) := by
      ext i
      by_cases hij : i = j
      · subst hij; simp [f]
      · simp [f, hij, Finset.mem_insert]
    have ha : Function.update f j (a j) = f := by
      ext i
      by_cases hij : i = j
      · subst hij; simp [f, hj]
      · simp [f, hij]
    let a' : Fin p → α := Function.update a j (b j)
    have hb : Function.update f j (b j) = fun i ↦ if i ∈ s' then a' i + b i else a' i := by
      ext i
      by_cases hij : i = j
      · subst hij; simp [f, a', hj]
      · simp [f, a', hij]
    have hdisj : Disjoint s'.powerset (s'.powerset.image (insert j)) := by
      refine Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ ?_
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht₂
      exact hj (Finset.mem_powerset.mp ht₁ (Finset.mem_insert_self j u))
    rw [hsplit, M.map_update_add, ha, hb, ih a b, ih a' b, Finset.powerset_insert,
      Finset.sum_union hdisj]
    congr 1
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun t ht ↦ ?_
      congr 1; ext i
      have hjt : j ∉ t := fun h ↦ hj (Finset.mem_powerset.mp ht h)
      by_cases hij : i = j
      · subst hij; simp [a', hjt]
      · simp [a', hij, Finset.mem_insert]
    · intro t₁ ht₁ t₂ ht₂ heq
      have h1 := Finset.mem_powerset.mp ht₁
      have h2 := Finset.mem_powerset.mp ht₂
      ext x
      have hx := congrArg (fun u ↦ x ∈ u) heq
      by_cases hxj : x = j
      · subst hxj; exact iff_of_false (fun h ↦ hj (h1 h)) (fun h ↦ hj (h2 h))
      · simpa [Finset.mem_insert, hxj] using hx

private lemma preLieCochain_prod_expand {p : ℕ}
    (f : PreLie.PreLieCochain R (g × V) (g × V) p) (ys : Fin p → g × V) (z : g × V) :
    f.apply ys z =
      ∑ t : Finset (Fin p),
        (f.apply (fun i ↦ if i ∈ t then (0, (ys i).2) else ((ys i).1, 0)) (z.1, 0) +
         f.apply (fun i ↦ if i ∈ t then (0, (ys i).2) else ((ys i).1, 0)) (0, z.2)) := by
  have hys : ys = fun i ↦ if i ∈ (Finset.univ : Finset (Fin p))
      then ((ys i).1, 0) + (0, (ys i).2) else ((ys i).1, 0) := by
    ext i <;> simp
  have hz : z = (z.1, 0) + (0, z.2) := by ext <;> simp
  conv_lhs => rw [hys, hz, f.apply_add_right]
  have h1 := congrArg (fun φ : (g × V) →ₗ[R] (g × V) ↦ φ (z.1, 0))
    (multilinearMap_update_add_finset f.toAlt.toMultilinearMap Finset.univ
      (fun i ↦ ((ys i).1, 0)) (fun i ↦ (0, (ys i).2)))
  have h2 := congrArg (fun φ : (g × V) →ₗ[R] (g × V) ↦ φ (0, z.2))
    (multilinearMap_update_add_finset f.toAlt.toMultilinearMap Finset.univ
      (fun i ↦ ((ys i).1, 0)) (fun i ↦ (0, (ys i).2)))
  simp only [LinearMap.sum_apply, Finset.powerset_univ] at h1 h2
  dsimp only [PreLie.PreLieCochain.apply_def]
  change (f.toAlt (fun i ↦ if i ∈ Finset.univ then ((ys i).1, 0) + (0, (ys i).2)
      else ((ys i).1, 0))) (z.1, 0) +
    (f.toAlt (fun i ↦ if i ∈ Finset.univ then ((ys i).1, 0) + (0, (ys i).2)
      else ((ys i).1, 0))) (0, z.2) = _
  change (f.toAlt.toMultilinearMap _) (z.1, 0) = _ at h1
  change (f.toAlt.toMultilinearMap _) (0, z.2) = _ at h2
  rw [show (f.toAlt (fun i ↦ if i ∈ Finset.univ then ((ys i).1, 0) + (0, (ys i).2)
      else ((ys i).1, 0))) =
    f.toAlt.toMultilinearMap (fun i ↦ if i ∈ Finset.univ then ((ys i).1, 0) + (0, (ys i).2)
      else ((ys i).1, 0)) from rfl]
  rw [h1, h2, Finset.sum_add_distrib]
  rfl

private lemma isPureTuple_setMask {p : ℕ} (t : Finset (Fin p)) (zIsV : Bool)
    (ys : Fin p → g × V) (z : g × V) :
    IsPureTuple (fun i ↦ decide (i ∈ t)) zIsV
      (fun i ↦ if i ∈ t then (0, (ys i).2) else ((ys i).1, 0))
      (if zIsV then (0, z.2) else (z.1, 0)) := by
  refine isPureTuple_iff.mpr ⟨fun i ↦ ?_, ?_⟩
  · by_cases hi : i ∈ t <;> simp [hi]
  · cases zIsV <;> simp

private lemma pureCountV_setMask {p : ℕ} (t : Finset (Fin p)) (zIsV : Bool) :
    pureCountV (fun i ↦ decide (i ∈ t)) zIsV = (t.card : ℤ) + (if zIsV then 1 else 0) := by
  have hfilt : (Finset.univ.filter fun i : Fin p ↦ decide (i ∈ t)) = t := by ext i; simp
  rw [pureCountV_def, hfilt]

private lemma pureCountG_setMask {p : ℕ} (t : Finset (Fin p)) (zIsV : Bool) :
    pureCountG (fun i ↦ decide (i ∈ t)) zIsV =
      ((p : ℤ) - (t.card : ℤ)) + (if zIsV then 0 else 1) := by
  have hs := pureCountG_add_pureCountV (fun i ↦ decide (i ∈ t)) zIsV
  have hv := pureCountV_setMask t zIsV
  cases zIsV <;> simp only [↓reduceIte, Bool.false_eq_true] at hv ⊢ <;> omega

private def restrictInlProjSnd : ((g × V) →ₗ[R] (g × V)) →ₗ[R] (g →ₗ[R] V) where
  toFun φ := (LinearMap.snd R g V).comp (φ.comp (LinearMap.inl R g V))
  map_add' _ _ := by ext x; simp
  map_smul' _ _ := by ext x; simp

/-- Bidegree isomorphism `C^{p+1 | -1}(g ⊕ V, g ⊕ V) ≃ₗ[R] C^{p+1}(g; V)`
(`main.tex`, line `838`). -/
def bidegreeNegOneEquiv (p : ℕ) :
    bidegreeSubmodule R g V p ((p : ℤ) + 1) (-1) (by omega) ≃ₗ[R] PreLie.PreLieCochain R g V p where
  toFun f :=
    ⟨restrictInlProjSnd.compAlternatingMap (f.1.toAlt.compLinearMap (LinearMap.inl R g V))⟩
  invFun c := ⟨liftCochainToV c, hasBidegree_liftCochainToV c⟩
  map_add' f₁ f₂ := by
    ext xs z
    simp [restrictInlProjSnd, LinearMap.compAlternatingMap_apply]
  map_smul' r f := by
    ext xs z
    simp [restrictInlProjSnd, LinearMap.compAlternatingMap_apply]
  left_inv f := by
    rcases f with ⟨f, hf⟩
    apply Subtype.ext
    refine PreLie.PreLieCochain.ext fun ys z ↦ ?_
    simp only [liftCochainToV_apply, PreLie.PreLieCochain.apply_mk,
      AlternatingMap.compLinearMap_apply, LinearMap.compAlternatingMap_apply,
      restrictInlProjSnd, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      LinearMap.snd_apply, LinearMap.inl_apply, ← PreLie.PreLieCochain.apply_def]
    rw [preLieCochain_prod_expand f ys z, Finset.sum_eq_single (∅ : Finset (Fin p))]
    · have hp_true : IsPureTuple (g := g) (V := V) (fun _ ↦ false) true
          (fun i ↦ ((ys i).1, 0)) (0, z.2) := isPureTuple_iff.mpr ⟨fun _ ↦ rfl, rfl⟩
      have hp_false : IsPureTuple (g := g) (V := V) (fun _ ↦ false) false
          (fun i ↦ ((ys i).1, 0)) (z.1, 0) := isPureTuple_iff.mpr ⟨fun _ ↦ rfl, rfl⟩
      have htrue : f.apply (fun i ↦ ((ys i).1, 0)) (0, z.2) = 0 := by
        have h2 := (mem_bidegreeSubmodule.mp hf).apply_pure hp_true
        have hV : pureCountV (fun _ : Fin p ↦ false) true = 1 := by
          simp [pureCountV_def]
        rw [hV, ite_eq_right (by omega), ite_eq_right (by omega)] at h2
        exact h2
      have h1 : (f.apply (fun i ↦ ((ys i).1, 0)) (z.1, 0)).1 = 0 := by
        have h2 := (mem_bidegreeSubmodule.mp hf).apply_pure hp_false
        have hV : pureCountV (fun _ : Fin p ↦ false) false = 0 := by
          simp [pureCountV_def]
        have hG : pureCountG (fun _ : Fin p ↦ false) false = (p : ℤ) + 1 := by
          have hs := pureCountG_add_pureCountV (fun _ : Fin p ↦ false) false
          omega
        rw [hG, hV, ite_eq_right (by omega), ite_eq_left ⟨rfl, by norm_num⟩] at h2
        exact h2
      simp only [Finset.notMem_empty, ↓reduceIte]
      rw [htrue, add_zero]
      exact Prod.ext h1.symm rfl
    · intro t _ ht
      have hpos : 1 ≤ (t.card : ℤ) := Int.ofNat_le.mpr (Finset.card_pos.mpr
        (Finset.nonempty_iff_ne_empty.mpr ht))
      have hf0 : f.apply (fun i ↦ if i ∈ t then (0, (ys i).2) else ((ys i).1, 0))
          (z.1, 0) = 0 := by
        have h2 := (mem_bidegreeSubmodule.mp hf).apply_pure (isPureTuple_setMask t false ys z)
        have hV := pureCountV_setMask t false
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hV
        rw [hV, ite_eq_right (by omega), ite_eq_right (by omega)] at h2
        simpa using h2
      have ht0 : f.apply (fun i ↦ if i ∈ t then (0, (ys i).2) else ((ys i).1, 0))
          (0, z.2) = 0 := by
        have h2 := (mem_bidegreeSubmodule.mp hf).apply_pure (isPureTuple_setMask t true ys z)
        have hV := pureCountV_setMask t true
        simp only [↓reduceIte] at hV
        rw [hV, ite_eq_right (by omega), ite_eq_right (by omega)] at h2
        simpa using h2
      rw [hf0, ht0, add_zero]
    · simp
  right_inv c := by
    refine PreLie.PreLieCochain.ext fun xs z ↦ ?_
    simp [restrictInlProjSnd, LinearMap.compAlternatingMap_apply, ← PreLie.PreLieCochain.apply_def]

/-- Bidegree `0 | 0` isomorphism `C^{0 | 0}(g ⊕ V, g ⊕ V) ≃ₗ[R] (g →ₗ[R] g) × (V →ₗ[R] V)`
(`main.tex`, line `837`, `k = 0`). -/
def bidegreeZeroZeroEquiv :
    bidegreeSubmodule R g V 0 0 0 rfl ≃ₗ[R] (g →ₗ[R] g) × (V →ₗ[R] V) where
  toFun f :=
    ((LinearMap.fst R g V).comp ((f.1.toAlt Fin.elim0).comp (LinearMap.inl R g V)),
     (LinearMap.snd R g V).comp ((f.1.toAlt Fin.elim0).comp (LinearMap.inr R g V)))
  invFun φ := ⟨PreLie.PreLieCochain.ofLinearMap (LinearMap.prodMap φ.1 φ.2), by
    refine mem_bidegreeSubmodule.mpr (hasBidegree_iff.mpr ⟨rfl, fun isV zIsV ys z hpure ↦ ?_⟩)
    have hpz := (isPureTuple_iff.mp hpure).2
    cases zIsV
    · simp only [Bool.false_eq_true, ↓reduceIte] at hpz
      have hG : pureCountG isV false = 1 := by
        simp [pureCountG_def, Finset.univ_eq_empty]
      have hV : pureCountV isV false = 0 := by
        simp [pureCountV_def, Finset.univ_eq_empty]
      simp [hG, hV, hpz]
    · simp only [↓reduceIte] at hpz
      have hG : pureCountG isV true = 0 := by
        simp [pureCountG_def, Finset.univ_eq_empty]
      have hV : pureCountV isV true = 1 := by
        simp [pureCountV_def, Finset.univ_eq_empty]
      simp [hG, hV, hpz]⟩
  map_add' f₁ f₂ := by ext x <;> rfl
  map_smul' r f := by ext x <;> rfl
  left_inv f := by
    rcases f with ⟨f, hf⟩
    apply Subtype.ext
    refine PreLie.PreLieCochain.ext fun ys z ↦ ?_
    dsimp only
    have hys : ys = Fin.elim0 := Subsingleton.elim _ _
    subst hys
    have hz : z = (z.1, 0) + (0, z.2) := by ext <;> simp
    conv_rhs => rw [hz, f.apply_add_right]
    have hpG : IsPureTuple (g := g) (V := V) Fin.elim0 false Fin.elim0 (z.1, (0 : V)) :=
      isPureTuple_iff.mpr ⟨fun i ↦ Fin.elim0 i, rfl⟩
    have hpV : IsPureTuple (g := g) (V := V) Fin.elim0 true Fin.elim0 ((0 : g), z.2) :=
      isPureTuple_iff.mpr ⟨fun i ↦ Fin.elim0 i, rfl⟩
    have hG0 := (mem_bidegreeSubmodule.mp hf).apply_pure hpG
    have hV0 := (mem_bidegreeSubmodule.mp hf).apply_pure hpV
    have hG_f : pureCountG (Fin.elim0 : Fin 0 → Bool) false = 1 := by
      simp [pureCountG_def, Finset.univ_eq_empty]
    have hV_f : pureCountV (Fin.elim0 : Fin 0 → Bool) false = 0 := by
      simp [pureCountV_def, Finset.univ_eq_empty]
    have hG_t : pureCountG (Fin.elim0 : Fin 0 → Bool) true = 0 := by
      simp [pureCountG_def, Finset.univ_eq_empty]
    have hV_t : pureCountV (Fin.elim0 : Fin 0 → Bool) true = 1 := by
      simp [pureCountV_def, Finset.univ_eq_empty]
    rw [hG_f, hV_f, ite_eq_left ⟨rfl, rfl⟩] at hG0
    rw [hG_t, hV_t, ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl⟩] at hV0
    simp only [PreLie.PreLieCochain.ofLinearMap_apply, LinearMap.prodMap_apply,
      LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.inl_apply,
      LinearMap.inr_apply, ← PreLie.PreLieCochain.apply_def]
    exact Prod.ext (by simp [hV0]) (by simp [hG0])
  right_inv φ := by
    refine Prod.ext (LinearMap.ext fun x ↦ ?_) (LinearMap.ext fun x ↦ ?_) <;>
      simp [← PreLie.PreLieCochain.apply_def]

private def insAt {k' : ℕ} (j : Fin (k' + 1)) : Equiv.Perm (Fin (k' + 1)) where
  toFun := Fin.snoc (α := fun _ ↦ Fin (k' + 1)) (Fin.succAbove j) j
  invFun i :=
    if hi : i = j then Fin.last k'
    else if hlt : i < j then ⟨i.1, by omega⟩
    else ⟨i.1 - 1, by
      have : j.1 < i.1 := Fin.lt_def.mp (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hi))
      omega⟩
  left_inv x := by
    dsimp only
    refine Fin.lastCases ?_ (fun i ↦ ?_) x
    · simp
    · rw [Fin.snoc_castSucc]
      have hne : j.succAbove i ≠ j := Fin.succAbove_ne j i
      simp only [hne, ↓reduceDIte]
      by_cases hij : i.castSucc < j
      · have hlt : j.succAbove i = i.castSucc := Fin.succAbove_of_castSucc_lt j i hij
        have hlt2 : j.succAbove i < j := hlt ▸ hij
        simp only [hlt2, ↓reduceDIte]
        ext; simp [hlt]
      · have hge : j ≤ i.castSucc := not_lt.mp hij
        have hgt : j.succAbove i = i.succ := Fin.succAbove_of_le_castSucc j i hge
        have hlt2 : ¬j.succAbove i < j := by
          rw [hgt, not_lt]
          exact le_trans hge (Fin.castSucc_le_succ i)
        simp only [hlt2, ↓reduceDIte]
        ext; simp [hgt]
  right_inv x := by
    dsimp only
    by_cases hx : x = j
    · subst hx; simp
    · simp only [hx, ↓reduceDIte]
      by_cases hlt : x < j
      · simp only [hlt, ↓reduceDIte]
        have hxlt : x.1 < k' := Nat.lt_of_lt_of_le (Fin.lt_def.mp hlt) (Nat.le_of_lt_succ j.isLt)
        let i : Fin k' := ⟨x.1, hxlt⟩
        have hic : (⟨x.1, by omega⟩ : Fin (k' + 1)) = i.castSucc := rfl
        rw [hic, Fin.snoc_castSucc, Fin.succAbove_of_castSucc_lt j i hlt]
        rfl
      · simp only [hlt, ↓reduceDIte]
        have hjlt : j.1 < x.1 := Fin.lt_def.mp (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hx))
        have hxle : x.1 ≤ k' := Nat.le_of_lt_succ x.isLt
        have hxm : x.1 - 1 < k' := by omega
        let i : Fin k' := ⟨x.1 - 1, hxm⟩
        have hic : (⟨x.1 - 1, by omega⟩ : Fin (k' + 1)) = i.castSucc := rfl
        have hle : j ≤ i.castSucc := by
          rw [Fin.le_def]
          change j.1 ≤ x.1 - 1
          omega
        rw [hic, Fin.snoc_castSucc, Fin.succAbove_of_le_castSucc j i hle]
        ext; simp [i]; omega

private lemma insAt_castAdd {k' : ℕ} (j : Fin (k' + 1)) (i : Fin k') :
    insAt j (Fin.castAdd 1 i) = Fin.succAbove j i := by
  change Fin.snoc (α := fun _ ↦ Fin (k' + 1)) (Fin.succAbove j) j i.castSucc =
    Fin.succAbove j i
  exact Fin.snoc_castSucc (α := fun _ ↦ Fin (k' + 1)) j j.succAbove i

private lemma insAt_natAdd {k' : ℕ} (j : Fin (k' + 1)) :
    insAt j (Fin.natAdd k' 0) = j := by
  have hlast : Fin.natAdd k' (0 : Fin 1) = Fin.last k' := by ext; simp
  change Fin.snoc (α := fun _ ↦ Fin (k' + 1)) (Fin.succAbove j) j (Fin.natAdd k' 0) = j
  rw [hlast]
  exact Fin.snoc_last (α := fun _ ↦ Fin (k' + 1)) j (Fin.succAbove j)

private lemma insAt_last_eq_one (k' : ℕ) :
    insAt (Fin.last k') = (1 : Equiv.Perm (Fin (k' + 1))) := by
  refine Equiv.Perm.ext fun x ↦ ?_
  refine Fin.lastCases ?_ (fun i ↦ ?_) x
  · simp [insAt]
  · change Fin.snoc (α := fun _ ↦ Fin (k' + 1))
      (Fin.succAbove (Fin.last k')) (Fin.last k') i.castSucc = i.castSucc
    rw [Fin.snoc_castSucc, Fin.succAbove_last]

private lemma unshuffle2_right_one_sum {M : Type*} [AddCommGroup M] (k' : ℕ)
    (F : Equiv.Perm (Fin (k' + 1)) → M) :
    (∑ σ ∈ PreLie.unshuffle2Finset k' 1, F σ) = ∑ j : Fin (k' + 1), F (insAt j) := by
  have hinj : ∀ σ₁ σ₂ : Equiv.Perm (Fin (k' + 1)),
      σ₁ ∈ PreLie.unshuffle2Finset k' 1 → σ₂ ∈ PreLie.unshuffle2Finset k' 1 →
      σ₁ (Fin.natAdd k' 0) = σ₂ (Fin.natAdd k' 0) → σ₁ = σ₂ := by
    intro σ₁ σ₂ h₁ h₂ heq
    rw [PreLie.mem_unshuffle2Finset_iff, PreLie.isUnshuffle2_def] at h₁ h₂
    have hrange : ∀ {σ : Equiv.Perm (Fin (k' + 1))},
        Set.range (fun i : Fin k' ↦ σ (Fin.castAdd 1 i)) =
          {x : Fin (k' + 1) | x ≠ σ (Fin.natAdd k' 0)} := by
      intro σ; ext x; simp only [Set.mem_range, Set.mem_ofPred_eq]
      refine ⟨fun ⟨i, hi⟩ h0 ↦ ?_, fun hx ↦ ?_⟩
      · have hci := σ.injective (hi.trans h0)
        simp [Fin.ext_iff] at hci
        omega
      · have h0 : σ.symm x ≠ Fin.natAdd k' 0 :=
          fun h ↦ hx (by rw [← h, Equiv.apply_symm_apply])
        have hlt : (σ.symm x : ℕ) < k' := by
          have : (σ.symm x : ℕ) ≠ k' := fun hk ↦ h0 (Fin.ext (by simp [hk]))
          omega
        refine ⟨⟨(σ.symm x : ℕ), hlt⟩, ?_⟩
        have hidx : Fin.castAdd 1 ⟨(σ.symm x : ℕ), hlt⟩ = σ.symm x := by ext; simp
        rw [hidx, Equiv.apply_symm_apply]
    have hhead : ∀ {σ : Equiv.Perm (Fin (k' + 1))},
        StrictMono (fun i : Fin k' ↦ σ (Fin.castAdd 1 i)) →
          (fun i : Fin k' ↦ σ (Fin.castAdd 1 i)) = Fin.succAbove (σ (Fin.natAdd k' 0)) :=
      fun {σ} hs ↦ (StrictMono.range_inj_of_wellFoundedLT hs
        (Fin.strictMono_succAbove _)).mp (by rw [hrange, Fin.range_succAbove]; rfl)
    refine Equiv.Perm.ext fun idx ↦ ?_
    by_cases hk : (idx : ℕ) = k'
    · have hidx : idx = Fin.natAdd k' 0 := by ext; simp [hk]
      rw [hidx]; exact heq
    · let i : Fin k' := ⟨(idx : ℕ), by omega⟩
      have hidx : Fin.castAdd 1 i = idx := by ext; simp [i]
      rw [← hidx]
      exact congrFun ((hhead h₁.1).trans (heq ▸ (hhead h₂.1).symm)) i
  have hmem : ∀ j : Fin (k' + 1), insAt j ∈ PreLie.unshuffle2Finset k' 1 := by
    intro j
    rw [PreLie.mem_unshuffle2Finset_iff, PreLie.isUnshuffle2_def]
    refine ⟨fun a b hab ↦ ?_, fun a b hab ↦ by omega⟩
    simpa [insAt_castAdd] using (Fin.strictMono_succAbove j) hab
  refine Finset.sum_nbij (fun σ ↦ σ (Fin.natAdd k' 0)) (fun _ _ ↦ Finset.mem_univ _)
    (fun σ₁ h₁ σ₂ h₂ heq ↦ hinj σ₁ σ₂ h₁ h₂ heq)
    (fun j _ ↦ ⟨insAt j, hmem j, insAt_natAdd j⟩)
    (fun σ hσ ↦ congrArg F
      (hinj σ (insAt (σ (Fin.natAdd k' 0))) hσ (hmem _) (insAt_natAdd _).symm))

private def restrictInlProjFst : ((g × V) →ₗ[R] (g × V)) →ₗ[R] (g →ₗ[R] g) where
  toFun φ := (LinearMap.fst R g V).comp (φ.comp (LinearMap.inl R g V))
  map_add' _ _ := by ext x; simp
  map_smul' _ _ := by ext x; simp

private def restrictInrProjSnd : ((g × V) →ₗ[R] (g × V)) →ₗ[R] (V →ₗ[R] V) where
  toFun φ := (LinearMap.snd R g V).comp (φ.comp (LinearMap.inr R g V))
  map_add' _ _ := by ext v; simp
  map_smul' _ _ := by ext v; simp

private def extractBaseSnd {k' : ℕ} (f : PreLie.PreLieCochain R (g × V) (g × V) (k' + 1)) :
    g [⋀^Fin k']→ₗ[R] (V →ₗ[R] g →ₗ[R] V) where
  toFun xs := LinearMap.mk₂ R
    (fun v w ↦
      (f.apply (Fin.snoc (α := fun _ ↦ g × V) (fun i ↦ (xs i, (0 : V))) ((0 : g), v))
        (w, (0 : V))).2)
    (fun v₁ v₂ w ↦ by
      have hs (v : V) : Function.update
          (Fin.snoc (α := fun _ ↦ g × V) (fun i ↦ (xs i, (0 : V))) (0 : g × V))
          (Fin.last k') ((0 : g), v) =
          Fin.snoc (α := fun _ ↦ g × V) (fun i ↦ (xs i, (0 : V))) ((0 : g), v) := by
        funext m; refine Fin.lastCases ?_ (fun i ↦ ?_) m <;> simp
      have h := congrArg Prod.snd (f.apply_update_add
        (Fin.snoc (α := fun _ ↦ g × V) (fun i ↦ (xs i, (0 : V))) (0 : g × V))
        (Fin.last k') ((0 : g), v₁) ((0 : g), v₂) (w, (0 : V)))
      simpa [hs] using h)
    (fun r v w ↦ by
      have hs (v : V) : Function.update
          (Fin.snoc (α := fun _ ↦ g × V) (fun i ↦ (xs i, (0 : V))) (0 : g × V))
          (Fin.last k') ((0 : g), v) =
          Fin.snoc (α := fun _ ↦ g × V) (fun i ↦ (xs i, (0 : V))) ((0 : g), v) := by
        funext m; refine Fin.lastCases ?_ (fun i ↦ ?_) m <;> simp
      have h := congrArg Prod.snd (f.apply_update_smul
        (Fin.snoc (α := fun _ ↦ g × V) (fun i ↦ (xs i, (0 : V))) (0 : g × V))
        (Fin.last k') r ((0 : g), v) (w, (0 : V)))
      simpa [hs] using h)
    (fun v w₁ w₂ ↦ by
      have h := congrArg Prod.snd
        (f.apply_add_right
          (Fin.snoc (α := fun _ ↦ g × V) (fun i ↦ (xs i, (0 : V))) ((0 : g), v))
          (w₁, (0 : V)) (w₂, (0 : V)))
      simpa using h)
    (fun r v w ↦ by
      have h := congrArg Prod.snd
        (f.apply_smul_right
          (Fin.snoc (α := fun _ ↦ g × V) (fun i ↦ (xs i, (0 : V))) ((0 : g), v))
          r (w, (0 : V)))
      simpa using h)
  map_update_add' xs idx x₁ x₂ := by
    ext v w
    have hs (x : g) : Function.update
        (Fin.snoc (α := fun _ ↦ g × V) (fun i ↦ (Function.update xs idx 0 i, (0 : V)))
          ((0 : g), v))
        idx.castSucc (x, (0 : V)) =
        Fin.snoc (α := fun _ ↦ g × V) (fun i ↦ (Function.update xs idx x i, (0 : V)))
          ((0 : g), v) := by
      funext m; refine Fin.lastCases ?_ (fun i ↦ ?_) m
      · simp [(Fin.castSucc_lt_last idx).ne.symm]
      · by_cases hi : i = idx
        · subst hi; simp
        · simp [hi]
    have h := congrArg Prod.snd (f.apply_update_add
      (Fin.snoc (α := fun _ ↦ g × V) (fun i ↦ (Function.update xs idx 0 i, (0 : V)))
        ((0 : g), v))
      idx.castSucc (x₁, (0 : V)) (x₂, (0 : V)) (w, (0 : V)))
    simpa [hs] using h
  map_update_smul' xs idx r x := by
    ext v w
    have hs (x : g) : Function.update
        (Fin.snoc (α := fun _ ↦ g × V) (fun i ↦ (Function.update xs idx 0 i, (0 : V)))
          ((0 : g), v))
        idx.castSucc (x, (0 : V)) =
        Fin.snoc (α := fun _ ↦ g × V) (fun i ↦ (Function.update xs idx x i, (0 : V)))
          ((0 : g), v) := by
      funext m; refine Fin.lastCases ?_ (fun i ↦ ?_) m
      · simp [(Fin.castSucc_lt_last idx).ne.symm]
      · by_cases hi : i = idx
        · subst hi; simp
        · simp [hi]
    have h := congrArg Prod.snd (f.apply_update_smul
      (Fin.snoc (α := fun _ ↦ g × V) (fun i ↦ (Function.update xs idx 0 i, (0 : V)))
        ((0 : g), v))
      idx.castSucc r (x, (0 : V)) (w, (0 : V)))
    simpa [hs] using h
  map_eq_zero_of_eq' xs i j h hij := by
    ext v w
    have h' : (Fin.snoc (α := fun _ ↦ g × V) (fun m ↦ (xs m, (0 : V))) ((0 : g), v)) i.castSucc =
        (Fin.snoc (α := fun _ ↦ g × V) (fun m ↦ (xs m, (0 : V))) ((0 : g), v)) j.castSucc := by
      simp [h]
    have hij' : i.castSucc ≠ j.castSucc := fun hc ↦ hij (Fin.castSucc_inj.mp hc)
    simp [f.map_eq_zero_of_eq _ h' hij' (w, (0 : V))]

private lemma extractBaseSnd_apply {k' : ℕ}
    (f : PreLie.PreLieCochain R (g × V) (g × V) (k' + 1)) (xs : Fin k' → g) (v : V) (w : g) :
    extractBaseSnd f xs v w =
      (f.apply (Fin.snoc (α := fun _ ↦ g × V) (fun i ↦ (xs i, (0 : V))) ((0 : g), v))
        (w, (0 : V))).2 := rfl

private def ofAlt0BaseFst {k' : ℕ} (f₁ : PreLie.PreLieCochain R g g (k' + 1)) :
    g [⋀^Fin (k' + 1)]→ₗ[R] (V [⋀^Fin 0]→ₗ[R] (g →ₗ[R] g)) :=
  (AlternatingMap.constLinearEquivOfIsEmpty (R' := R) (M'' := V) (ι := Fin 0)).toLinearMap
    |>.compAlternatingMap f₁.toAlt

private def ofAlt0FibSnd {k' : ℕ} (f₂ : g [⋀^Fin (k' + 1)]→ₗ[R] (V →ₗ[R] V)) :
    g [⋀^Fin (k' + 1)]→ₗ[R] (V [⋀^Fin 0]→ₗ[R] (V →ₗ[R] V)) :=
  (AlternatingMap.constLinearEquivOfIsEmpty (R' := R) (M'' := V) (ι := Fin 0)).toLinearMap
    |>.compAlternatingMap f₂

private def ofSubsingletonLin : (V →ₗ[R] g →ₗ[R] V) →ₗ[R] (V [⋀^Fin 1]→ₗ[R] (g →ₗ[R] V)) where
  toFun := AlternatingMap.ofSubsingleton R V (g →ₗ[R] V) (0 : Fin 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma ofSubsingletonLin_apply (φ : V →ₗ[R] g →ₗ[R] V) (vs : Fin 1 → V) :
    ofSubsingletonLin φ vs = φ (vs 0) := by
  change AlternatingMap.ofSubsingleton R V (g →ₗ[R] V) (0 : Fin 1) φ vs = φ (vs 0)
  simp

private def ofAlt1BaseSnd {k' : ℕ} (f₃ : g [⋀^Fin k']→ₗ[R] (V →ₗ[R] g →ₗ[R] V)) :
    g [⋀^Fin k']→ₗ[R] (V [⋀^Fin 1]→ₗ[R] (g →ₗ[R] V)) :=
  ofSubsingletonLin.compAlternatingMap f₃

private lemma liftBaseFst_apply {k' : ℕ} (f₁ : PreLie.PreLieCochain R g g (k' + 1))
    (ys : Fin (k' + 1) → g × V) (z : g × V) :
    ((liftHorizBaseFst (ofAlt0BaseFst (V := V) f₁)).domCongr (Nat.add_zero (k' + 1))).apply ys z =
      (f₁.apply (fun i ↦ (ys i).1) z.1, (0 : V)) := by
  rw [PreLie.PreLieCochain.domCongr_apply, liftHorizBaseFst_apply,
    PreLie.unshuffle2Finset_zero_right, Finset.sum_singleton, Equiv.Perm.sign_one, one_smul]
  rfl

private lemma liftFibSnd_apply {k' : ℕ} (f₂ : g [⋀^Fin (k' + 1)]→ₗ[R] (V →ₗ[R] V))
    (ys : Fin (k' + 1) → g × V) (z : g × V) :
    ((liftHorizFiberSnd (ofAlt0FibSnd f₂)).domCongr (Nat.add_zero (k' + 1))).apply ys z =
      ((0 : g), f₂ (fun i ↦ (ys i).1) z.2) := by
  rw [PreLie.PreLieCochain.domCongr_apply, liftHorizFiberSnd_apply,
    PreLie.unshuffle2Finset_zero_right, Finset.sum_singleton, Equiv.Perm.sign_one, one_smul]
  rfl

private lemma liftBaseSnd_apply {k' : ℕ} (f₃ : g [⋀^Fin k']→ₗ[R] (V →ₗ[R] g →ₗ[R] V))
    (ys : Fin (k' + 1) → g × V) (z : g × V) :
    (liftHorizBaseSnd (ofAlt1BaseSnd f₃)).apply ys z =
      ∑ j : Fin (k' + 1), Equiv.Perm.sign (insAt j) •
        ((0 : g), f₃ (fun i ↦ (ys (j.succAbove i)).1) (ys j).2 z.1) := by
  rw [liftHorizBaseSnd_apply, unshuffle2_right_one_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [ofAlt1BaseSnd, LinearMap.compAlternatingMap_apply, ofSubsingletonLin_apply,
    insAt_castAdd, insAt_natAdd]

/-- Bidegree `(k' + 1) | 0` isomorphism
`C^{k'+1 | 0}(g ⊕ V, g ⊕ V) ≃ₗ[R]`
`C^{k'+2}(g; g) × Hom(∧^{k'+1} g ⊗ V, V) × Hom(∧^{k'} g ⊗ V ⊗ g, V)`
(`main.tex`, line `837`, `k = k' + 1 ≥ 1`). -/
def bidegreeSuccZeroEquiv (k' : ℕ) :
    bidegreeSubmodule R g V (k' + 1) ((k' : ℤ) + 1) 0 (by omega) ≃ₗ[R]
      PreLie.PreLieCochain R g g (k' + 1) ×
        (g [⋀^Fin (k' + 1)]→ₗ[R] (V →ₗ[R] V)) ×
        (g [⋀^Fin k']→ₗ[R] (V →ₗ[R] g →ₗ[R] V)) where
  toFun f :=
    (⟨restrictInlProjFst.compAlternatingMap (f.1.toAlt.compLinearMap (LinearMap.inl R g V))⟩,
     restrictInrProjSnd.compAlternatingMap (f.1.toAlt.compLinearMap (LinearMap.inl R g V)),
     extractBaseSnd f.1)
  invFun p :=
    ⟨((liftHorizBaseFst (ofAlt0BaseFst (V := V) p.1)).domCongr (Nat.add_zero (k' + 1))) +
        ((liftHorizFiberSnd (ofAlt0FibSnd p.2.1)).domCongr (Nat.add_zero (k' + 1))) +
        liftHorizBaseSnd (ofAlt1BaseSnd p.2.2), by
      have h1 := HasBidegree.domCongr (Nat.add_zero (k' + 1))
        (hasBidegree_liftHorizBaseFst (ofAlt0BaseFst (V := V) p.1))
      have h2 := HasBidegree.domCongr (Nat.add_zero (k' + 1))
        (hasBidegree_liftHorizFiberSnd (ofAlt0FibSnd p.2.1))
      have h3 := hasBidegree_liftHorizBaseSnd (ofAlt1BaseSnd p.2.2)
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_self] at h1 h2 h3
      exact mem_bidegreeSubmodule.mpr ((h1.add h2).add h3)⟩
  map_add' f₁ f₂ := by
    refine Prod.ext (PreLie.PreLieCochain.ext fun xs z ↦ ?_)
      (Prod.ext (AlternatingMap.ext fun xs ↦ LinearMap.ext fun v ↦ ?_)
        (AlternatingMap.ext fun xs ↦ LinearMap.ext₂ fun v w ↦ ?_))
    · simp [restrictInlProjFst, LinearMap.compAlternatingMap_apply]
    · simp [restrictInrProjSnd, LinearMap.compAlternatingMap_apply]
    · simp [extractBaseSnd]
  map_smul' r f := by
    refine Prod.ext (PreLie.PreLieCochain.ext fun xs z ↦ ?_)
      (Prod.ext (AlternatingMap.ext fun xs ↦ LinearMap.ext fun v ↦ ?_)
        (AlternatingMap.ext fun xs ↦ LinearMap.ext₂ fun v w ↦ ?_))
    · simp [restrictInlProjFst, LinearMap.compAlternatingMap_apply]
    · simp [restrictInrProjSnd, LinearMap.compAlternatingMap_apply]
    · simp [extractBaseSnd]
  left_inv f := by
    rcases f with ⟨f, hf⟩
    apply Subtype.ext
    refine PreLie.PreLieCochain.ext fun ys z ↦ ?_
    dsimp only
    simp only [PreLie.PreLieCochain.add_apply, liftBaseFst_apply, liftFibSnd_apply,
      liftBaseSnd_apply, PreLie.PreLieCochain.apply_mk, AlternatingMap.compLinearMap_apply,
      LinearMap.compAlternatingMap_apply, restrictInlProjFst, restrictInrProjSnd,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, LinearMap.inl_apply, LinearMap.inr_apply,
      ← PreLie.PreLieCochain.apply_def, extractBaseSnd_apply]
    rw [preLieCochain_prod_expand f ys z]
    have hsplit_sum : ∀ G : Finset (Fin (k' + 1)) → g × V,
        (∀ t : Finset (Fin (k' + 1)), 2 ≤ t.card → G t = 0) →
        (∑ t : Finset (Fin (k' + 1)), G t) = G ∅ + ∑ j : Fin (k' + 1), G {j} := by
      intro G hG
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t ↦ t.card ≤ 1)]
      have hhi : (∑ t ∈ Finset.univ.filter (fun t : Finset (Fin (k' + 1)) ↦ ¬t.card ≤ 1),
          G t) = 0 := Finset.sum_eq_zero fun t ht ↦ hG t (by
        have := (Finset.mem_filter.mp ht).2; omega)
      rw [hhi, add_zero]
      rw [← Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter fun t : Finset (Fin (k' + 1)) ↦ t.card ≤ 1) (fun t ↦ t.card = 0)]
      congr 1
      · have hf0 : (Finset.univ.filter fun t : Finset (Fin (k' + 1)) ↦ t.card ≤ 1).filter
            (fun t ↦ t.card = 0) = {∅} := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Finset.card_eq_zero]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨by simp [h], h⟩⟩
        rw [hf0, Finset.sum_singleton]
      · refine Finset.sum_nbij' (fun t ↦ t.toList.headD 0) (fun j ↦ {j}) ?_ ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro j _; simp
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (by omega : t.card = 1)
          subst ha; simp
        · intro j _; simp
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (by omega : t.card = 1)
          subst ha; simp
    rw [hsplit_sum]
    · have hp_false : IsPureTuple (g := g) (V := V) (fun _ ↦ false) false
          (fun i ↦ ((ys i).1, 0)) (z.1, 0) := isPureTuple_iff.mpr ⟨fun _ ↦ rfl, rfl⟩
      have hp_true : IsPureTuple (g := g) (V := V) (fun _ ↦ false) true
          (fun i ↦ ((ys i).1, 0)) (0, z.2) := isPureTuple_iff.mpr ⟨fun _ ↦ rfl, rfl⟩
      have hzero_empty : f.apply (fun i ↦ ((ys i).1, 0)) (z.1, 0) =
          ((f.apply (fun i ↦ ((ys i).1, 0)) (z.1, 0)).1, 0) := by
        have h2 := (mem_bidegreeSubmodule.mp hf).apply_pure hp_false
        have hV : pureCountV (fun _ : Fin (k' + 1) ↦ false) false = 0 := by
          simp [pureCountV_def]
        have hG : pureCountG (fun _ : Fin (k' + 1) ↦ false) false = (k' : ℤ) + 2 := by
          have hs := pureCountG_add_pureCountV (fun _ : Fin (k' + 1) ↦ false) false
          omega
        rw [hG, hV, ite_eq_left ⟨by omega, rfl⟩] at h2
        exact Prod.ext rfl h2
      have hzero_fib : f.apply (fun i ↦ ((ys i).1, 0)) (0, z.2) =
          (0, (f.apply (fun i ↦ ((ys i).1, 0)) (0, z.2)).2) := by
        have h2 := (mem_bidegreeSubmodule.mp hf).apply_pure hp_true
        have hV : pureCountV (fun _ : Fin (k' + 1) ↦ false) true = 1 := by
          simp [pureCountV_def]
        have hG : pureCountG (fun _ : Fin (k' + 1) ↦ false) true = (k' : ℤ) + 1 := by
          have hs := pureCountG_add_pureCountV (fun _ : Fin (k' + 1) ↦ false) true
          omega
        rw [hG, hV, ite_eq_right (by omega), ite_eq_left ⟨rfl, by norm_num⟩] at h2
        exact Prod.ext h2 rfl
      have hsing : ∀ j : Fin (k' + 1),
          f.apply (fun i ↦ if i ∈ ({j} : Finset (Fin (k' + 1))) then (0, (ys i).2)
            else ((ys i).1, 0)) (z.1, 0) +
          f.apply (fun i ↦ if i ∈ ({j} : Finset (Fin (k' + 1))) then (0, (ys i).2)
            else ((ys i).1, 0)) (0, z.2) =
          Equiv.Perm.sign (insAt j) •
            (0, (f.apply (Fin.snoc (α := fun _ ↦ g × V)
              (fun i ↦ ((ys (j.succAbove i)).1, 0)) (0, (ys j).2)) (z.1, 0)).2) := by
        intro j
        have hz0 : f.apply (fun i ↦ if i ∈ ({j} : Finset (Fin (k' + 1))) then (0, (ys i).2)
            else ((ys i).1, 0)) (0, z.2) = 0 := by
          have h2 := (mem_bidegreeSubmodule.mp hf).apply_pure
            (isPureTuple_setMask {j} true ys z)
          have hV := pureCountV_setMask {j} true
          simp only [Finset.card_singleton, Nat.cast_one, ↓reduceIte] at hV
          rw [hV, ite_eq_right (by omega), ite_eq_right (by omega)] at h2
          simpa using h2
        rw [hz0, add_zero]
        let ysj : Fin (k' + 1) → g × V :=
          fun i ↦ if i ∈ ({j} : Finset (Fin (k' + 1))) then (0, (ys i).2) else ((ys i).1, 0)
        have hcomp : ysj ∘ insAt j =
            Fin.snoc (α := fun _ ↦ g × V) (fun i ↦ ((ys (j.succAbove i)).1, (0 : V)))
              ((0 : g), (ys j).2) := by
          funext m; refine Fin.lastCases ?_ (fun i ↦ ?_) m
          · have hl : insAt j (Fin.last k') = j := by
              simpa [show Fin.natAdd k' (0 : Fin 1) = Fin.last k' by ext; simp] using
                insAt_natAdd j
            simp [ysj, hl]
          · change ysj (insAt j (Fin.castAdd 1 i)) =
              Fin.snoc (α := fun _ ↦ g × V) (fun i ↦ ((ys (j.succAbove i)).1, (0 : V)))
                ((0 : g), (ys j).2) i.castSucc
            rw [insAt_castAdd, Fin.snoc_castSucc]
            simp [ysj, Fin.succAbove_ne j i]
        have hperm := f.map_perm ysj (insAt j) (z.1, 0)
        rw [hcomp] at hperm
        have hsq : Equiv.Perm.sign (insAt j) * Equiv.Perm.sign (insAt j) = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign (insAt j)) with h | h <;> simp [h]
        have hscale : f.apply ysj (z.1, 0) =
            Equiv.Perm.sign (insAt j) •
              f.apply (Fin.snoc (α := fun _ ↦ g × V)
                (fun i ↦ ((ys (j.succAbove i)).1, 0)) (0, (ys j).2)) (z.1, 0) := by
          rw [hperm, smul_smul, hsq, one_smul]
        have hpure_snoc : IsPureTuple (fun m : Fin (k' + 1) ↦ decide (m = Fin.last k')) false
            (Fin.snoc (α := fun _ ↦ g × V) (fun i ↦ ((ys (j.succAbove i)).1, 0)) (0, (ys j).2))
            (z.1, 0) := by
          refine isPureTuple_iff.mpr ⟨fun m ↦ ?_, rfl⟩
          refine Fin.lastCases ?_ (fun i ↦ ?_) m
          · simp
          · have hne : i.castSucc ≠ Fin.last k' := (Fin.castSucc_lt_last i).ne
            simp [hne]
        have hsnoc0 : (f.apply (Fin.snoc (α := fun _ ↦ g × V)
            (fun i ↦ ((ys (j.succAbove i)).1, 0)) (0, (ys j).2)) (z.1, 0)).1 = 0 := by
          have h2 := (mem_bidegreeSubmodule.mp hf).apply_pure hpure_snoc
          have hV : pureCountV (fun m : Fin (k' + 1) ↦ decide (m = Fin.last k')) false = 1 := by
            have hfilt : (Finset.univ.filter fun m : Fin (k' + 1) ↦
                decide (m = Fin.last k')) = {Fin.last k'} := by ext m; simp
            rw [pureCountV_def, hfilt]
            simp
          have hG : pureCountG (fun m : Fin (k' + 1) ↦ decide (m = Fin.last k')) false =
              (k' : ℤ) + 1 := by
            have hs := pureCountG_add_pureCountV
              (fun m : Fin (k' + 1) ↦ decide (m = Fin.last k')) false
            omega
          rw [hG, hV, ite_eq_right (by omega), ite_eq_left ⟨rfl, by norm_num⟩] at h2
          exact h2
        rw [hscale]
        congr 1; exact Prod.ext hsnoc0 rfl
      simp only [Finset.notMem_empty, ↓reduceIte]
      rw [← hzero_empty, ← hzero_fib]
      have hsum_j :
          (∑ j : Fin (k' + 1), Equiv.Perm.sign (insAt j) •
            (0, (f.apply (Fin.snoc (α := fun _ ↦ g × V)
              (fun i ↦ ((ys (j.succAbove i)).1, 0)) (0, (ys j).2)) (z.1, 0)).2)) =
          ∑ j : Fin (k' + 1),
            (f.apply (fun i ↦ if i ∈ ({j} : Finset (Fin (k' + 1))) then (0, (ys i).2)
              else ((ys i).1, 0)) (z.1, 0) +
            f.apply (fun i ↦ if i ∈ ({j} : Finset (Fin (k' + 1))) then (0, (ys i).2)
              else ((ys i).1, 0)) (0, z.2)) :=
        Finset.sum_congr rfl fun j _ ↦ (hsing j).symm
      rw [hsum_j]
    · intro t ht
      have hf0 : f.apply (fun i ↦ if i ∈ t then (0, (ys i).2) else ((ys i).1, 0))
          (z.1, 0) = 0 := by
        have h2 := (mem_bidegreeSubmodule.mp hf).apply_pure (isPureTuple_setMask t false ys z)
        have hV := pureCountV_setMask t false
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hV
        rw [hV, ite_eq_right (by omega), ite_eq_right (by omega)] at h2
        simpa using h2
      have ht0 : f.apply (fun i ↦ if i ∈ t then (0, (ys i).2) else ((ys i).1, 0))
          (0, z.2) = 0 := by
        have h2 := (mem_bidegreeSubmodule.mp hf).apply_pure (isPureTuple_setMask t true ys z)
        have hV := pureCountV_setMask t true
        simp only [↓reduceIte] at hV
        rw [hV, ite_eq_right (by omega), ite_eq_right (by omega)] at h2
        simpa using h2
      rw [hf0, ht0, add_zero]
  right_inv p := by
    rcases p with ⟨f₁, f₂, f₃⟩
    refine Prod.ext (PreLie.PreLieCochain.ext fun xs w ↦ ?_)
      (Prod.ext (AlternatingMap.ext fun xs ↦ LinearMap.ext fun v ↦ ?_)
        (AlternatingMap.ext fun xs ↦ LinearMap.ext₂ fun v w ↦ ?_))
    · dsimp only
      have hfst (φ : (g × V) →ₗ[R] (g × V)) (x : g) : restrictInlProjFst φ x = (φ (x, 0)).1 := rfl
      rw [PreLie.PreLieCochain.apply_mk, LinearMap.compAlternatingMap_apply, hfst,
        AlternatingMap.compLinearMap_apply]
      simp only [LinearMap.inl_apply]
      rw [← PreLie.PreLieCochain.apply_def, PreLie.PreLieCochain.add_apply,
        PreLie.PreLieCochain.add_apply, liftBaseFst_apply, liftFibSnd_apply, liftBaseSnd_apply]
      simp
    · dsimp only
      have hsnd (φ : (g × V) →ₗ[R] (g × V)) (v' : V) :
          restrictInrProjSnd φ v' = (φ (0, v')).2 := rfl
      rw [LinearMap.compAlternatingMap_apply, hsnd, AlternatingMap.compLinearMap_apply]
      simp only [LinearMap.inl_apply]
      rw [← PreLie.PreLieCochain.apply_def, PreLie.PreLieCochain.add_apply,
        PreLie.PreLieCochain.add_apply, liftBaseFst_apply, liftFibSnd_apply, liftBaseSnd_apply]
      simp
    · dsimp only
      rw [extractBaseSnd_apply, PreLie.PreLieCochain.add_apply, PreLie.PreLieCochain.add_apply,
        liftBaseFst_apply, liftFibSnd_apply, liftBaseSnd_apply]
      have hsum :
          (∑ j : Fin (k' + 1), Equiv.Perm.sign (insAt j) •
            ((0 : g), f₃
              (fun i ↦ (Fin.snoc (α := fun _ ↦ g × V)
                (fun m ↦ (xs m, (0 : V))) ((0 : g), v) (j.succAbove i)).1)
              (Fin.snoc (α := fun _ ↦ g × V)
                (fun m ↦ (xs m, (0 : V))) ((0 : g), v) j).2 w)) =
          ((0 : g), f₃ xs v w) := by
        rw [Finset.sum_eq_single (Fin.last k')]
        · simp [insAt_last_eq_one, Fin.succAbove_last]
        · intro j _ hj
          have h0 : (Fin.snoc (α := fun _ ↦ g × V)
              (fun m ↦ (xs m, (0 : V))) ((0 : g), v) j).2 = 0 := by
            have hlt : j < Fin.last k' := lt_of_le_of_ne (Fin.le_last j) hj
            have hjk : (j : ℕ) < k' := hlt
            let j' : Fin k' := ⟨(j : ℕ), hjk⟩
            have hj' : j'.castSucc = j := Fin.ext rfl
            rw [← hj', Fin.snoc_castSucc]
          simp [h0]
        · simp
      simp only [Prod.snd_add, map_zero, add_zero, zero_add]
      exact congrArg Prod.snd hsum

end BidegreeIsomorphisms

end Papers.arxiv_2302_07178
