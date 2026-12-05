module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Brookes, Victoria Gould, Nik
   Ruskuc, "Coherency properties for monoids of transformations and partitions",
   arXiv:2312.13665, https://arxiv.org/abs/2312.13665, DOI: https://doi.org/10.1112/mtk.70005.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13665.TransformationCarrier
public import PaperLib.GroupTheory.Semigroup.PartitionMonoid

/-!
# Weak Left and Right Coherency of Transformation and Partition Monoids

Formalizes Section 3 of Brookes, Gould, and Ruškuc
(arXiv:2312.13665):
- Explicit characterization of the right congruence $\langle (1, s) \rangle$
  (`rightConGen_singleton_one_eq`, `\ref{lem:r cong gen by (1,g)}`).
- Identification of $r(e \Delta)$ with $\langle (1, e) \rangle$ for idempotents $e$
  (`rightAnnCong_bot_idem_eq`, `\ref{cor:idem}`).
- Reduction of weak right/left coherency in regular monoids to finite generation of intersections
  of principal ideals (`isWeaklyRightCoherent_iff_principalRightIdeal_inf_isFG`,
  `isWeaklyLeftCoherent_iff_principalLeftIdeal_inter_isFG`, `\ref{pro:regwc}`).
- Weak right and weak left coherency of $\mathcal{I}_X$, $\mathcal{T}_X$, $\mathcal{PT}_X$, and
  $\mathcal{P}_X$ (`partialPerm_isWeaklyRightCoherent`, `endOp_isWeaklyRightCoherent`,
  `partialTransformation_isWeaklyRightCoherent`, `partialPerm_isWeaklyLeftCoherent`,
  `endOp_isWeaklyLeftCoherent`, `partialTransformation_isWeaklyLeftCoherent`,
  `partitionDiagram_isWeaklyRightCoherent`, `partitionDiagram_isWeaklyLeftCoherent`,
  `\ref{thm:Ix Tx PTx WRC}`, `\ref{thm:Ix Tx PTx WLC}`, `\ref{thm: Px WRC}`).

## Source correspondence

- `main.tex`:
  - Lemma `\label{lem:r cong gen by (1,g)}`: `rightConGen_singleton_one_eq`
  - Corollary `\label{cor:idem}`: `rightAnnCong_bot_idem_eq`
  - Corollary `\label{pro:regwc}`: `isWeaklyRightCoherent_iff_principalRightIdeal_inf_isFG`,
    `isWeaklyLeftCoherent_iff_principalLeftIdeal_inter_isFG`
  - Theorem `\label{thm:Ix Tx PTx WRC}`: `partialPerm_isWeaklyRightCoherent`,
    `endOp_isWeaklyRightCoherent`, `partialTransformation_isWeaklyRightCoherent`
  - Theorem `\label{thm:Ix Tx PTx WLC}`: `partialPerm_isWeaklyLeftCoherent`,
    `endOp_isWeaklyLeftCoherent`, `partialTransformation_isWeaklyLeftCoherent`
  - Theorem `\label{thm: Px WRC}`: `partitionDiagram_isWeaklyRightCoherent`,
    `partitionDiagram_isWeaklyLeftCoherent`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_13665

open InverseSemigroup Semigroup

/-! ### 1. General Lemmas for Weak Coherency in Regular Monoids -/

section GeneralWeakCoherency

/-- In any monoid `S`, `(rightConGen {(1, s)}).rel u v` holds iff `s ^ m * u = s ^ n * v` for some
`m, n : ℕ` (`\ref{lem:r cong gen by (1,g)}`). -/
theorem rightConGen_singleton_one_eq {S : Type*} [Monoid S] (s u v : S) :
    (rightConGen ({(1, s)} : Set (S × S))).rel u v ↔ ∃ m n : ℕ, s ^ m * u = s ^ n * v := by
  constructor
  · intro huv
    let κ : RightCon S :=
      Semigroup.RightCon.ofMulRight (fun x y ↦ ∃ m n : ℕ, s ^ m * x = s ^ n * y)
        { refl := fun x ↦ ⟨0, 0, rfl⟩
          symm := fun ⟨m, n, h⟩ ↦ ⟨n, m, h.symm⟩
          trans := fun {x y z} ⟨m, n, h₁⟩ ⟨k, l, h₂⟩ ↦
            ⟨k + m, n + l, by
              calc s ^ (k + m) * x = s ^ k * (s ^ m * x) := by rw [pow_add, mul_assoc]
                _ = s ^ k * (s ^ n * y) := by rw [h₁]
                _ = s ^ n * (s ^ k * y) := by
                    rw [← mul_assoc, ← mul_assoc, ← pow_add, Nat.add_comm k n, pow_add]
                _ = s ^ n * (s ^ l * z) := by rw [h₂]
                _ = s ^ (n + l) * z := by rw [pow_add, mul_assoc]⟩ }
        fun ⟨m, n, h⟩ c ↦ ⟨m, n, by rw [← mul_assoc, h, mul_assoc]⟩
    have hle : rightConGen ({(1, s)} : Set (S × S)) ≤ κ := by
      refine rightConGen_le_iff.mpr fun p hp ↦ ?_
      rw [Set.mem_singleton_iff.mp hp]
      exact ⟨1, 0, by simp⟩
    exact hle huv
  · rintro ⟨m, n, hmn⟩
    let ρ := rightConGen ({(1, s)} : Set (S × S))
    have h1s : ρ.rel 1 s := rightConGen_of_mem (Set.mem_singleton (1, s))
    have hpow : ∀ k : ℕ, ρ.rel 1 (s ^ k) := by
      intro k
      induction k with
      | zero => rw [pow_zero]; exact ρ.refl 1
      | succ k ih =>
        have hstep : ρ.rel (1 * s ^ k) (s * s ^ k) := ρ.mul_right h1s (s ^ k)
        rw [one_mul, ← pow_succ'] at hstep
        exact ρ.trans ih hstep
    have hu : ρ.rel u (s ^ m * u) := by
      simpa only [one_mul] using ρ.mul_right (hpow m) u
    have hv : ρ.rel v (s ^ n * v) := by
      simpa only [one_mul] using ρ.mul_right (hpow n) v
    rw [hmn] at hu
    exact ρ.trans hu (ρ.symm hv)

/-- For an idempotent `e` in a monoid `S`, `rightAnnCong e ⊥ = rightConGen {(1, e)}`
(`\ref{cor:idem}`). -/
theorem rightAnnCong_bot_idem_eq {S : Type*} [Monoid S] {e : S} (he : IsIdempotentElem e) :
    rightAnnCong e ⊥ = rightConGen ({(1, e)} : Set (S × S)) := by
  have he_pow : ∀ k : ℕ, e * e ^ k = e := by
    intro k
    induction k with
    | zero => rw [pow_zero, mul_one]
    | succ k ih => rw [pow_succ', ← mul_assoc, he.eq, ih]
  refine RightCon.ext_rel_iff.mpr fun u v ↦ ?_
  rw [rightAnnCong_bot_rel_iff, rightConGen_singleton_one_eq]
  constructor
  · intro huv
    exact ⟨1, 1, by simpa only [pow_one] using huv⟩
  · rintro ⟨m, n, hmn⟩
    calc e * u = (e * e ^ m) * u := by rw [he_pow m]
      _ = e * (e ^ m * u) := mul_assoc e (e ^ m) u
      _ = e * (e ^ n * v) := by rw [hmn]
      _ = (e * e ^ n) * v := (mul_assoc e (e ^ n) v).symm
      _ = e * v := by rw [he_pow n]

/-- A regular monoid `S` is weakly right coherent iff `a * S ∩ b * S` is finitely generated for
all `a, b : S` (`\ref{pro:regwc}`). -/
theorem isWeaklyRightCoherent_iff_principalRightIdeal_inf_isFG {S : Type*} [Monoid S]
    (hS : Semigroup.IsRegular S) :
    IsWeaklyRightCoherent S ↔
      ∀ a b : S, ((principalRightIdeal a).inter (principalRightIdeal b)).IsFG := by
  refine ⟨fun h a b ↦ (h a b).1, fun h a b ↦ ⟨h a b, ?_⟩⟩
  obtain ⟨y, hy⟩ := hS a
  let e : S := y * a
  have he : IsIdempotentElem e := by
    change (y * a) * (y * a) = y * a
    rw [mul_assoc, ← mul_assoc a y a, hy]
  have hann : rightAnnCong a ⊥ = rightAnnCong e ⊥ := by
    refine RightCon.ext_rel_iff.mpr fun u v ↦ ?_
    simp only [rightAnnCong_bot_rel_iff]
    refine ⟨fun huv ↦ ?_, fun huv ↦ ?_⟩
    · change (y * a) * u = (y * a) * v
      rw [mul_assoc, huv, ← mul_assoc]
    · have h' := congrArg (a * ·) huv
      change a * ((y * a) * u) = a * ((y * a) * v) at h'
      rwa [← mul_assoc a (y * a), ← mul_assoc a y a, hy,
        ← mul_assoc a (y * a), ← mul_assoc a y a, hy] at h'
  change (rightAnnCong a ⊥).IsFG
  rw [hann, rightAnnCong_bot_idem_eq he]
  exact rightCon_isFG_iff.mpr ⟨{(1, e)}, by simp⟩

private theorem isRegular_mulOpposite {S : Type*} [Semigroup S] (hS : Semigroup.IsRegular S) :
    Semigroup.IsRegular Sᵐᵒᵖ := by
  intro a
  obtain ⟨y, hy⟩ := hS a.unop
  refine ⟨MulOpposite.op y, MulOpposite.unop_injective ?_⟩
  change a.unop * (y * a.unop) = a.unop
  rwa [← mul_assoc]

/-- A regular monoid `S` is weakly left coherent iff `S * a ∩ S * b` is finitely generated for
all `a, b : S` (`\ref{pro:regwc}`). -/
theorem isWeaklyLeftCoherent_iff_principalLeftIdeal_inter_isFG {S : Type*} [Monoid S]
    (hS : Semigroup.IsRegular S) :
    IsWeaklyLeftCoherent S ↔
      ∀ a b : S, ((principalLeftIdeal a).inter (principalLeftIdeal b)).IsFG := by
  rw [isWeaklyLeftCoherent_iff_left]
  refine ⟨fun h a b ↦ (h a b).1, fun h a b ↦ ⟨h a b, ?_⟩⟩
  have hop := (isWeaklyRightCoherent_iff_principalRightIdeal_inf_isFG
    (isRegular_mulOpposite hS)).mpr fun a' b' ↦ ?_
  · exact (hop (MulOpposite.op a) (MulOpposite.op b)).2
  · obtain ⟨F, hF_mem, hF_gen⟩ := Semigroup.LeftIdeal.isFG_monoid_iff.mp (h a'.unop b'.unop)
    refine Semigroup.RightIdeal.isFG_monoid_iff.mpr
      ⟨F.map ⟨MulOpposite.op, MulOpposite.op_injective⟩, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩
      rcases LeftIdeal.mem_inter_iff.mp (hF_mem u hu) with ⟨hua, hub⟩
      obtain ⟨s, hs⟩ := mem_principalLeftIdeal_iff.mp hua
      obtain ⟨t, ht⟩ := mem_principalLeftIdeal_iff.mp hub
      exact RightIdeal.mem_inter_iff.mpr
        ⟨mem_principalRightIdeal_iff.mpr ⟨MulOpposite.op s, congrArg MulOpposite.op hs⟩,
         mem_principalRightIdeal_iff.mpr ⟨MulOpposite.op t, congrArg MulOpposite.op ht⟩⟩
    · intro y hy
      rcases RightIdeal.mem_inter_iff.mp hy with ⟨hya, hyb⟩
      obtain ⟨s, hs⟩ := mem_principalRightIdeal_iff.mp hya
      obtain ⟨t, ht⟩ := mem_principalRightIdeal_iff.mp hyb
      obtain ⟨u, huF, v, huv⟩ := hF_gen y.unop
        (LeftIdeal.mem_inter_iff.mpr
          ⟨mem_principalLeftIdeal_iff.mpr ⟨s.unop, congrArg MulOpposite.unop hs⟩,
           mem_principalLeftIdeal_iff.mpr ⟨t.unop, congrArg MulOpposite.unop ht⟩⟩)
      exact ⟨MulOpposite.op u, Finset.mem_map.mpr ⟨u, huF, rfl⟩,
        MulOpposite.op v, congrArg MulOpposite.op huv⟩

end GeneralWeakCoherency

/-! ### 2. Weak Coherency of $\mathcal{PT}_X$, $\mathcal{T}_X$, and $\mathcal{I}_X$ -/

section TransformationWeakCoherency

/-- The partial transformation monoid `PartialTransformation X` ($\mathcal{PT}_X$) is weakly
right coherent (`\ref{thm:Ix Tx PTx WRC}`). -/
theorem partialTransformation_isWeaklyRightCoherent (X : Type*) :
    IsWeaklyRightCoherent (PartialTransformation X) := by
  classical
  rw [isWeaklyRightCoherent_iff_principalRightIdeal_inf_isFG (PartialTransformation.isRegular X)]
  intro α β
  let K : Setoid X := α.extKerSetoid ⊔ β.extKerSetoid
  let Y : Set X := {x ∈ α.dom ∩ β.dom | ∀ y : X, K x y → y ∈ α.dom ∩ β.dom}
  have hY_closed : ∀ {x y : X}, x ∈ Y → K x y → y ∈ Y := by
    intro x y hx hxy
    exact ⟨hx.2 y hxy, fun z hyz ↦ hx.2 z (K.trans' hxy hyz)⟩
  let ε : PartialTransformation X :=
    ⟨fun x ↦ if hx : x ∈ Y then Part.some (Quotient.out (Quotient.mk K x)) else Part.none⟩
  have hε_dom : ε.dom = Y := by
    ext x
    rw [PartialTransformation.mem_dom_iff]
    by_cases hx : x ∈ Y <;> simp [ε, hx]
  have hε_ker_of_mem : ∀ {x y : X}, x ∈ Y → y ∈ Y → (ε.extKerSetoid x y ↔ K x y) := by
    intro x y hx hy
    change (if hx' : x ∈ Y then Part.some (Quotient.out (Quotient.mk K x)) else Part.none) =
      (if hy' : y ∈ Y then Part.some (Quotient.out (Quotient.mk K y)) else Part.none) ↔ K x y
    simp only [hx, hy, ↓reduceDIte, Part.some_inj, Quotient.out_inj, Quotient.eq]
  have hε_ker_not_mem : ∀ {x y : X}, x ∉ Y → y ∉ Y → ε.extKerSetoid x y := by
    intro x y hx hy
    change (if hx' : x ∈ Y then Part.some (Quotient.out (Quotient.mk K x)) else Part.none) =
      (if hy' : y ∈ Y then Part.some (Quotient.out (Quotient.mk K y)) else Part.none)
    simp only [hx, hy, ↓reduceDIte]
  have hinf :
      (principalRightIdeal α).inter (principalRightIdeal β) = principalRightIdeal ε := by
    apply le_antisymm
    · intro δ hδ
      rcases RightIdeal.mem_inter_iff.mp hδ with ⟨hδα, hδβ⟩
      rw [mem_principalRightIdeal_iff_greenRLE, PartialTransformation.greenRLE_iff] at hδα hδβ ⊢
      have hK_le : K ≤ δ.extKerSetoid := sup_le hδα.2 hδβ.2
      have hδ_dom_sub : δ.dom ⊆ Y := by
        intro x hx
        refine ⟨⟨hδα.1 hx, hδβ.1 hx⟩, fun y hxy ↦ ?_⟩
        have hy_dom : y ∈ δ.dom := by
          rcases PartialTransformation.mem_dom_iff.mp hx with ⟨z, hz⟩
          refine PartialTransformation.mem_dom_iff.mpr ⟨z, ?_⟩
          have hker : δ.extKerSetoid x y := hK_le hxy
          exact hker ▸ hz
        exact ⟨hδα.1 hy_dom, hδβ.1 hy_dom⟩
      refine ⟨by rwa [hε_dom], fun x y hxy ↦ ?_⟩
      by_cases hx : x ∈ Y
      · have hy : y ∈ Y := by
          by_contra hy
          change (if hx' : x ∈ Y then Part.some _ else Part.none) =
            (if hy' : y ∈ Y then Part.some _ else Part.none) at hxy
          simp only [hx, hy, ↓reduceDIte] at hxy
          have hmem := Part.mem_some (Quotient.out (Quotient.mk K x))
          rw [hxy] at hmem
          exact Part.notMem_none _ hmem
        exact hK_le ((hε_ker_of_mem hx hy).mp hxy)
      · have hy : y ∉ Y := by
          intro hy
          change (if hx' : x ∈ Y then Part.some _ else Part.none) =
            (if hy' : y ∈ Y then Part.some _ else Part.none) at hxy
          simp only [hx, hy, ↓reduceDIte] at hxy
          have hmem := Part.mem_some (Quotient.out (Quotient.mk K y))
          rw [← hxy] at hmem
          exact Part.notMem_none _ hmem
        have hxδ : x ∉ δ.dom := fun h ↦ hx (hδ_dom_sub h)
        have hyδ : y ∉ δ.dom := fun h ↦ hy (hδ_dom_sub h)
        change δ.toPFun x = δ.toPFun y
        exact Part.ext fun z ↦
          ⟨fun hz ↦ False.elim (hxδ (PartialTransformation.mem_dom_iff.mpr ⟨z, hz⟩)),
           fun hz ↦ False.elim (hyδ (PartialTransformation.mem_dom_iff.mpr ⟨z, hz⟩))⟩
    · intro δ hδ
      rw [mem_principalRightIdeal_iff_greenRLE] at hδ
      refine RightIdeal.mem_inter_iff.mpr ⟨?_, ?_⟩
      · rw [mem_principalRightIdeal_iff_greenRLE]
        refine hδ.trans (PartialTransformation.greenRLE_iff.mpr
          ⟨fun x hx ↦ ((hε_dom ▸ hx).1).1, fun x y hxy ↦ ?_⟩)
        have hK : K x y := (le_sup_left : α.extKerSetoid ≤ K) hxy
        by_cases hx : x ∈ Y
        · exact (hε_ker_of_mem hx (hY_closed hx hK)).mpr hK
        · exact hε_ker_not_mem hx fun hy ↦ hx (hY_closed hy (K.symm' hK))
      · rw [mem_principalRightIdeal_iff_greenRLE]
        refine hδ.trans (PartialTransformation.greenRLE_iff.mpr
          ⟨fun x hx ↦ ((hε_dom ▸ hx).1).2, fun x y hxy ↦ ?_⟩)
        have hK : K x y := (le_sup_right : β.extKerSetoid ≤ K) hxy
        by_cases hx : x ∈ Y
        · exact (hε_ker_of_mem hx (hY_closed hx hK)).mpr hK
        · exact hε_ker_not_mem hx fun hy ↦ hx (hY_closed hy (K.symm' hK))
  rw [hinf]
  exact isFG_principalRightIdeal ε

/-- The full transformation monoid `(Function.End X)ᵐᵒᵖ` ($\mathcal{T}_X$) is weakly right
coherent (`\ref{thm:Ix Tx PTx WRC}`). -/
theorem endOp_isWeaklyRightCoherent (X : Type*) :
    IsWeaklyRightCoherent (Function.End X)ᵐᵒᵖ := by
  rw [isWeaklyRightCoherent_iff_principalRightIdeal_inf_isFG (Semigroup.isRegular_endOp X)]
  intro a b
  let K : Setoid X := Setoid.ker a.unop ⊔ Setoid.ker b.unop
  let ε : (Function.End X)ᵐᵒᵖ := MulOpposite.op fun x ↦ Quotient.out (Quotient.mk K x)
  have hker_ε : Setoid.ker ε.unop = K := by
    ext x y
    change Quotient.out (Quotient.mk K x) = Quotient.out (Quotient.mk K y) ↔ K x y
    rw [Quotient.out_inj, Quotient.eq]
  have hinf :
      (principalRightIdeal a).inter (principalRightIdeal b) = principalRightIdeal ε := by
    refine SetLike.ext fun c ↦ ?_
    rw [RightIdeal.mem_inter_iff, mem_principalRightIdeal_iff_greenRLE,
      mem_principalRightIdeal_iff_greenRLE, mem_principalRightIdeal_iff_greenRLE,
      ← MulOpposite.op_unop a, ← MulOpposite.op_unop b, ← MulOpposite.op_unop c,
      ← MulOpposite.op_unop ε, Semigroup.endOp_greenRLE_iff_ker_le,
      Semigroup.endOp_greenRLE_iff_ker_le, Semigroup.endOp_greenRLE_iff_ker_le,
      hker_ε, sup_le_iff]
  rw [hinf]
  exact isFG_principalRightIdeal ε

/-- The symmetric inverse monoid `InverseSemigroup.PartialPerm X` ($\mathcal{I}_X$) is weakly right
coherent (`\ref{thm:Ix Tx PTx WRC}`). -/
theorem partialPerm_isWeaklyRightCoherent (X : Type*) :
    IsWeaklyRightCoherent (PartialPerm X) := by
  rw [isWeaklyRightCoherent_iff_principalRightIdeal_inf_isFG
    (RegularStarSemigroup.isRegular (PartialPerm X))]
  intro α β
  let ε : PartialPerm X := PartialPerm.partialId (α.dom ∩ β.dom)
  have hinf :
      (principalRightIdeal α).inter (principalRightIdeal β) = principalRightIdeal ε := by
    refine SetLike.ext fun γ ↦ ?_
    simp only [RightIdeal.mem_inter_iff, mem_principalRightIdeal_iff_greenRLE,
      partialPerm_greenRLE_iff, ε, PartialPerm.dom_partialId, Set.subset_inter_iff]
  rw [hinf]
  exact isFG_principalRightIdeal ε

/-- The partial transformation monoid `PartialTransformation X` ($\mathcal{PT}_X$) is weakly left
coherent (`\ref{thm:Ix Tx PTx WLC}`). -/
theorem partialTransformation_isWeaklyLeftCoherent (X : Type*) :
    IsWeaklyLeftCoherent (PartialTransformation X) := by
  classical
  rw [isWeaklyLeftCoherent_iff_principalLeftIdeal_inter_isFG (PartialTransformation.isRegular X)]
  intro α β
  let I : Set X := α.im ∩ β.im
  let ε : PartialTransformation X :=
    ⟨fun x ↦ if hx : x ∈ I then Part.some x else Part.none⟩
  have hε_im : ε.im = I := by
    ext y
    rw [PartialTransformation.mem_im_iff]
    constructor
    · rintro ⟨x, hx⟩
      change y ∈ if hx' : x ∈ I then Part.some x else Part.none at hx
      by_cases hx' : x ∈ I <;> simp only [hx', ↓reduceDIte, Part.mem_some_iff,
        Part.notMem_none] at hx
      exact hx ▸ hx'
    · intro hy
      refine ⟨y, ?_⟩
      change y ∈ if hx' : y ∈ I then Part.some y else Part.none
      simp [hy]
  have hinter :
      (principalLeftIdeal α).inter (principalLeftIdeal β) = principalLeftIdeal ε := by
    refine SetLike.ext fun γ ↦ ?_
    simp only [LeftIdeal.mem_inter_iff, mem_principalLeftIdeal_iff_greenLLE,
      PartialTransformation.greenLLE_iff, hε_im, I, Set.subset_inter_iff]
  rw [hinter]
  exact isFG_principalLeftIdeal ε

/-- The full transformation monoid `(Function.End X)ᵐᵒᵖ` ($\mathcal{T}_X$) is weakly left
coherent (`\ref{thm:Ix Tx PTx WLC}`). -/
theorem endOp_isWeaklyLeftCoherent (X : Type*) :
    IsWeaklyLeftCoherent (Function.End X)ᵐᵒᵖ := by
  classical
  rw [isWeaklyLeftCoherent_iff_principalLeftIdeal_inter_isFG (Semigroup.isRegular_endOp X)]
  intro a b
  let I : Set X := Set.range a.unop ∩ Set.range b.unop
  by_cases hI : I.Nonempty
  · let y₀ : X := hI.some
    let ε : (Function.End X)ᵐᵒᵖ := MulOpposite.op fun x ↦ if x ∈ I then x else y₀
    have hε_ran : Set.range ε.unop = I := by
      ext y
      change (∃ x, (if x ∈ I then x else y₀) = y) ↔ y ∈ I
      constructor
      · rintro ⟨x, rfl⟩
        by_cases hx : x ∈ I <;> simp [hx, y₀, hI.some_mem]
      · intro hy
        exact ⟨y, by simp [hy]⟩
    have hinter :
        (principalLeftIdeal a).inter (principalLeftIdeal b) = principalLeftIdeal ε := by
      refine SetLike.ext fun c ↦ ?_
      rw [LeftIdeal.mem_inter_iff, mem_principalLeftIdeal_iff_greenLLE,
        mem_principalLeftIdeal_iff_greenLLE, mem_principalLeftIdeal_iff_greenLLE,
        ← MulOpposite.op_unop a, ← MulOpposite.op_unop b, ← MulOpposite.op_unop c,
        ← MulOpposite.op_unop ε, Semigroup.endOp_greenLLE_iff_range_subset,
        Semigroup.endOp_greenLLE_iff_range_subset, Semigroup.endOp_greenLLE_iff_range_subset,
        hε_ran, Set.subset_inter_iff]
    rw [hinter]
    exact isFG_principalLeftIdeal ε
  · rw [Set.not_nonempty_iff_eq_empty] at hI
    by_cases hX : Nonempty X
    · obtain ⟨x₀⟩ := hX
      refine LeftIdeal.isFG_of_eq_bot_or_principal (Or.inl fun c hc ↦ ?_)
      rw [LeftIdeal.mem_inter_iff, mem_principalLeftIdeal_iff_greenLLE,
        mem_principalLeftIdeal_iff_greenLLE, ← MulOpposite.op_unop a, ← MulOpposite.op_unop b,
        ← MulOpposite.op_unop c, Semigroup.endOp_greenLLE_iff_range_subset,
        Semigroup.endOp_greenLLE_iff_range_subset] at hc
      have hsub : Set.range c.unop ⊆ I := Set.subset_inter hc.1 hc.2
      rw [hI] at hsub
      exact Set.notMem_empty (c.unop x₀) (hsub ⟨x₀, rfl⟩)
    · have hab : a = b := MulOpposite.unop_injective (funext fun x ↦ False.elim (hX ⟨x⟩))
      subst hab
      have hinter :
          (principalLeftIdeal a).inter (principalLeftIdeal a) = principalLeftIdeal a :=
        SetLike.ext fun _ ↦ by simp only [LeftIdeal.mem_inter_iff, and_self]
      rw [hinter]
      exact isFG_principalLeftIdeal a

/-- The symmetric inverse monoid `InverseSemigroup.PartialPerm X` ($\mathcal{I}_X$) is weakly left
coherent (`\ref{thm:Ix Tx PTx WLC}`). -/
theorem partialPerm_isWeaklyLeftCoherent (X : Type*) :
    IsWeaklyLeftCoherent (PartialPerm X) := by
  rw [isWeaklyLeftCoherent_iff_principalLeftIdeal_inter_isFG
    (RegularStarSemigroup.isRegular (PartialPerm X))]
  intro α β
  let ε : PartialPerm X := PartialPerm.partialId (α.ran ∩ β.ran)
  have hinter :
      (principalLeftIdeal α).inter (principalLeftIdeal β) = principalLeftIdeal ε := by
    refine SetLike.ext fun γ ↦ ?_
    simp only [LeftIdeal.mem_inter_iff, mem_principalLeftIdeal_iff_greenLLE,
      partialPerm_greenLLE_iff, ε, PartialPerm.ran_partialId, Set.subset_inter_iff]
  rw [hinter]
  exact isFG_principalLeftIdeal ε

end TransformationWeakCoherency

/-! ### 3. Weak Right and Left Coherency of the Partition Monoid $\mathcal{P}_X$ -/

section PartitionWeakCoherency

/-- The partition monoid `Semigroup.PartitionDiagram X` ($\mathcal{P}_X$) is weakly right coherent
(`\ref{thm: Px WRC}`). -/
theorem partitionDiagram_isWeaklyRightCoherent (X : Type*) :
    IsWeaklyRightCoherent (PartitionDiagram X) := by
  classical
  rw [isWeaklyRightCoherent_iff_principalRightIdeal_inf_isFG
    (RegularStarSemigroup.isRegular (PartitionDiagram X))]
  intro α β
  by_cases hemp :
      ∀ γ : PartitionDiagram X, γ ∉ (principalRightIdeal α).inter (principalRightIdeal β)
  · exact RightIdeal.isFG_of_eq_bot_or_principal (Or.inl hemp)
  · push Not at hemp
    obtain ⟨γ₀, hγ₀⟩ := hemp
    rcases RightIdeal.mem_inter_iff.mp hγ₀ with ⟨hγ₀α, hγ₀β⟩
    rw [mem_principalRightIdeal_iff_greenRLE, PartitionDiagram.greenRLE_iff] at hγ₀α hγ₀β
    let K : Setoid X := α.ker ⊔ β.ker
    let D : Set X := α.dom ∩ β.dom
    have hK_le_γ₀ : K ≤ γ₀.ker := sup_le hγ₀α.2.1 hγ₀β.2.1
    have hD_closed : ∀ {x y : X}, x ∈ D → K x y → y ∈ D := by
      intro x y hx hxy
      have hγ_ker : γ₀.ker x y := hK_le_γ₀ hxy
      refine ⟨?_, ?_⟩
      · by_contra hyα
        exact hyα (PartitionDiagram.dom_closed_ker hx.1
          (α.ker.symm' (hγ₀α.2.2 hyα (γ₀.ker.symm' hγ_ker))))
      · by_contra hyβ
        exact hyβ (PartitionDiagram.dom_closed_ker hx.2
          (β.ker.symm' (hγ₀β.2.2 hyβ (γ₀.ker.symm' hγ_ker))))
    let φ : X ⊕ X → (Bool × Quotient K) ⊕ X := fun
      | Sum.inl x => Sum.inl (decide (x ∈ D), Quotient.mk K x)
      | Sum.inr y =>
          if hy : ∃ x ∈ D, Quotient.out (Quotient.mk K x) = y then
            Sum.inl (true, Quotient.mk K (Classical.choose hy))
          else Sum.inr y
    let δ : PartitionDiagram X := ⟨Setoid.ker φ⟩
    have hδ_ker : δ.ker = K := by
      ext x y
      change φ (Sum.inl x) = φ (Sum.inl y) ↔ K x y
      simp only [φ, Sum.inl.injEq, Prod.mk.injEq, decide_eq_decide, Quotient.eq]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨fun hx ↦ hD_closed hx h, fun hy ↦ hD_closed hy (K.symm' h)⟩, h⟩⟩
    have hδ_dom : δ.dom = D := by
      ext x
      rw [PartitionDiagram.mem_dom_iff]
      constructor
      · rintro ⟨y, hy⟩
        change φ (Sum.inl x) = φ (Sum.inr y) at hy
        dsimp only [φ] at hy
        split_ifs at hy with hcond
        simp only [Sum.inl.injEq, Prod.mk.injEq, decide_eq_true_eq] at hy
        exact hy.1
      · intro hx
        let y : X := Quotient.out (Quotient.mk K x)
        have hy : ∃ x' ∈ D, Quotient.out (Quotient.mk K x') = y := ⟨x, hx, rfl⟩
        refine ⟨y, ?_⟩
        change φ (Sum.inl x) = φ (Sum.inr y)
        dsimp only [φ]
        simp only [hy, ↓reduceDIte]
        have hx'_spec := Classical.choose_spec hy
        have hmk_eq : Quotient.mk K (Classical.choose hy) = Quotient.mk K x :=
          Quotient.out_inj.mp hx'_spec.2
        simp only [hx, decide_true, hmk_eq]
    have hδ_mem : δ ∈ (principalRightIdeal α).inter (principalRightIdeal β) := by
      refine RightIdeal.mem_inter_iff.mpr ⟨?_, ?_⟩
      · rw [mem_principalRightIdeal_iff_greenRLE, PartitionDiagram.greenRLE_iff, hδ_dom, hδ_ker]
        refine ⟨Set.inter_subset_left, le_sup_left, fun x y hx hxy ↦ ?_⟩
        exact hγ₀α.2.2 hx (hK_le_γ₀ hxy)
      · rw [mem_principalRightIdeal_iff_greenRLE, PartitionDiagram.greenRLE_iff, hδ_dom, hδ_ker]
        refine ⟨Set.inter_subset_right, le_sup_right, fun x y hx hxy ↦ ?_⟩
        exact hγ₀β.2.2 hx (hK_le_γ₀ hxy)
    have hinf :
        (principalRightIdeal α).inter (principalRightIdeal β) = principalRightIdeal δ := by
      apply le_antisymm
      · intro γ hγ
        rcases RightIdeal.mem_inter_iff.mp hγ with ⟨hγα, hγβ⟩
        rw [mem_principalRightIdeal_iff_greenRLE, PartitionDiagram.greenRLE_iff] at hγα hγβ ⊢
        rw [hδ_dom, hδ_ker]
        refine ⟨Set.subset_inter hγα.1 hγβ.1, sup_le hγα.2.1 hγβ.2.1, fun x y hx hxy ↦ ?_⟩
        rw [Set.mem_inter_iff, not_and_or] at hx
        rcases hx with hxα | hxβ
        · exact (le_sup_left : α.ker ≤ K) (hγα.2.2 hxα hxy)
        · exact (le_sup_right : β.ker ≤ K) (hγβ.2.2 hxβ hxy)
      · intro γ hγ
        obtain ⟨s, rfl⟩ := mem_principalRightIdeal_iff.mp hγ
        exact ((principalRightIdeal α).inter (principalRightIdeal β)).mul_right_mem hδ_mem s
    rw [hinf]
    exact isFG_principalRightIdeal δ

/-- Anti-isomorphism `(PartitionDiagram X)ᵐᵒᵖ ≃* PartitionDiagram X` induced by vertical reflection
`star`. -/
def partitionDiagramOpMulEquiv (X : Type*) :
    (PartitionDiagram X)ᵐᵒᵖ ≃* PartitionDiagram X where
  toFun a := star a.unop
  invFun b := MulOpposite.op (star b)
  left_inv a := MulOpposite.unop_injective (star_star a.unop)
  right_inv b := star_star b
  map_mul' a b := PartitionDiagram.star_mul_eq b.unop a.unop

/-- The partition monoid `Semigroup.PartitionDiagram X` ($\mathcal{P}_X$) is weakly left coherent
(`\ref{thm: Px WRC}`). -/
theorem partitionDiagram_isWeaklyLeftCoherent (X : Type*) :
    IsWeaklyLeftCoherent (PartitionDiagram X) :=
  (MulEquiv.isWeaklyRightCoherent_iff (partitionDiagramOpMulEquiv X)).mpr
    (partitionDiagram_isWeaklyRightCoherent X)

end PartitionWeakCoherency

end Papers.arxiv_2312_13665
