module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Elisa Fernandes, Claudio Alexandre
   Piedade, "The degrees of the orientation-preserving automorphism groups of toroidal maps and
   hypermaps", arXiv:2308.16841, https://arxiv.org/abs/2308.16841, DOI:
   https://doi.org/10.1007/s10801-025-01418-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Presentation.Basic
public import Papers.arxiv_2308_16841.CoreFreeImprimitivity
public import Papers.arxiv_2308_16841.TranslationLattices

/-!
# Presentations and Semidirect Isomorphisms for Toroidal Map and Hypermap Rotational Groups

This module formalizes the two-generator group presentations of the orientation-preserving
automorphism (rotational) groups of the toroidal maps $\{4,4\}_{(s_1,s_2)}$,
$\{3,6\}_{(s_1,s_2)}$, and $\{6,3\}_{(s_1,s_2)}$, and the toroidal hypermap $(3,3,3)_{(s_1,s_2)}$,
and constructs explicit multiplicative group isomorphisms (`MulEquiv`) onto the semidirect product
models `Model44`, `Model36`, and `Model333` from `TranslationLattices.lean`, following Section 2
and Table 1 of Maria Elisa Fernandes and Claudio Alexandre Piedade, *The degrees of the
orientation-preserving automorphism groups of toroidal maps and hypermaps* (`arXiv:2308.16841`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* Free-group generators and relator sets on `FreeGroup (Fin 2)`:
  `genA`, `genB`, `relators44`, `relators36`, `relators63`, `relators333`.
* Explicit group isomorphisms (`MulEquiv`):
  * `presentedGroup44EquivModel44` : `PresentedGroup (relators44 s₁ s₂) ≃* Model44 s₁ s₂`
  * `presentedGroup36EquivModel36` : `PresentedGroup (relators36 s₁ s₂) ≃* Model36 s₁ s₂`
  * `presentedGroup63EquivPresentedGroup36` :
    `PresentedGroup (relators63 s₁ s₂) ≃* PresentedGroup (relators36 s₁ s₂)`
  * `presentedGroup63EquivModel36` : `PresentedGroup (relators63 s₁ s₂) ≃* Model36 s₁ s₂`
  * `presentedGroup333EquivModel333` : `PresentedGroup (relators333 s₁ s₂) ≃* Model333 s₁ s₂`
* Transfer of faithful transitive permutation degrees:
  `faithfulTransitiveDegrees_presentedGroup44`, `faithfulTransitiveDegrees_presentedGroup36`,
  `faithfulTransitiveDegrees_presentedGroup63`, `faithfulTransitiveDegrees_presentedGroup333`.

## Source correspondence

* `ChiralToroidalMaps.tex` (`arXiv:2308.16841`):
  * Section 2 (lines 194–263, Table 1 `\label{translations}`): two-generator presentations of
    the rotational groups of $\{4,4\}_{(s_1,s_2)}$, $\{3,6\}_{(s_1,s_2)}$, $\{6,3\}_{(s_1,s_2)}$
    (by duality $a \leftrightarrow b$), and $(3,3,3)_{(s_1,s_2)}$, conjugation relations in
    Table 1, and semidirect product decompositions $T \rtimes \langle b \rangle$.
-/

public section

namespace Papers.arxiv_2308_16841

/-! ### Free-Group Generators and Presentation Relator Sets -/

/-- First free generator `a = FreeGroup.of 0` in `FreeGroup (Fin 2)`. -/
@[expose] def genA : FreeGroup (Fin 2) := FreeGroup.of 0

/-- Second free generator `b = FreeGroup.of 1` in `FreeGroup (Fin 2)`. -/
@[expose] def genB : FreeGroup (Fin 2) := FreeGroup.of 1

/-- Relator set `{a⁴, b⁴, (ab)², (ab⁻¹)^{s₁}(a⁻¹b)^{s₂}}` for the rotational group of the
toroidal map `{4,4}_{(s₁,s₂)}`. -/
@[expose] def relators44 (s₁ s₂ : ℕ) : Set (FreeGroup (Fin 2)) :=
  {genA ^ 4, genB ^ 4, (genA * genB) ^ 2, (genA * genB⁻¹) ^ s₁ * (genA⁻¹ * genB) ^ s₂}

/-- Relator set `{a³, b⁶, (ab)², (ab⁻²)^{s₁}(a⁻¹b²)^{s₂}}` for the rotational group of the
toroidal map `{3,6}_{(s₁,s₂)}`. -/
@[expose] def relators36 (s₁ s₂ : ℕ) : Set (FreeGroup (Fin 2)) :=
  {genA ^ 3, genB ^ 6, (genA * genB) ^ 2,
    (genA * genB ^ (-2 : ℤ)) ^ s₁ * (genA⁻¹ * genB ^ 2) ^ s₂}

/-- Relator set `{a⁶, b³, (ab)², (ba⁻²)^{s₁}(b⁻¹a²)^{s₂}}` for the rotational group of the dual
toroidal map `{6,3}_{(s₁,s₂)}`, obtained from `{3,6}_{(s₁,s₂)}` by interchanging `a` and `b`. -/
@[expose] def relators63 (s₁ s₂ : ℕ) : Set (FreeGroup (Fin 2)) :=
  {genA ^ 6, genB ^ 3, (genA * genB) ^ 2,
    (genB * genA ^ (-2 : ℤ)) ^ s₁ * (genB⁻¹ * genA ^ 2) ^ s₂}

/-- Relator set `{a³, b³, (ab)³, (ab⁻¹)^{s₁}(a⁻¹b)^{s₂}}` for the rotational group of the
toroidal hypermap `(3,3,3)_{(s₁,s₂)}`. -/
@[expose] def relators333 (s₁ s₂ : ℕ) : Set (FreeGroup (Fin 2)) :=
  {genA ^ 3, genB ^ 3, (genA * genB) ^ 3, (genA * genB⁻¹) ^ s₁ * (genA⁻¹ * genB) ^ s₂}

/-! ### Shared Quotient-Translation and Semidirect Lifting Helpers -/

private def finTwoPair {α : Type*} (a b : α) : Fin 2 → α
  | 0 => a
  | 1 => b

private theorem presentedGroup_of_two_rels {R : Set (FreeGroup (Fin 2))} {r : FreeGroup (Fin 2)}
    (hr : r ∈ R) : PresentedGroup.mk R r = 1 :=
  PresentedGroup.mk_eq_one_iff.mpr (Subgroup.subset_normalClosure hr)

private def quotPairHom {G : Type*} [Group G] (L : AddSubgroup (ℤ × ℤ)) (u v : G)
    (hcomm : Commute u v) (hL : ∀ w ∈ L, u ^ w.1 * v ^ w.2 = 1) :
    Multiplicative ((ℤ × ℤ) ⧸ L) →* G where
  toFun x := Quotient.liftOn' (Multiplicative.toAdd x) (fun w ↦ u ^ w.1 * v ^ w.2)
    fun w₁ w₂ hrel ↦ by
    have hmem : -w₁ + w₂ ∈ L := QuotientAddGroup.leftRel_apply.mp hrel
    have h0 : u ^ (-w₁.1 + w₂.1) * v ^ (-w₁.2 + w₂.2) = 1 := hL (-w₁ + w₂) hmem
    have heq : (u ^ w₁.1 * v ^ w₁.2)⁻¹ * (u ^ w₂.1 * v ^ w₂.2) =
        u ^ (-w₁.1 + w₂.1) * v ^ (-w₁.2 + w₂.2) := by
      calc (u ^ w₁.1 * v ^ w₁.2)⁻¹ * (u ^ w₂.1 * v ^ w₂.2)
          = ((v ^ w₁.2)⁻¹ * (u ^ w₁.1)⁻¹) * (u ^ w₂.1 * v ^ w₂.2) := by rw [mul_inv_rev]
        _ = ((u ^ w₁.1)⁻¹ * (v ^ w₁.2)⁻¹) * (u ^ w₂.1 * v ^ w₂.2) := by
              rw [← zpow_neg, ← zpow_neg, (hcomm.zpow_zpow (-w₁.1) (-w₁.2)).symm.eq]
        _ = (u ^ w₁.1)⁻¹ * ((v ^ w₁.2)⁻¹ * u ^ w₂.1) * v ^ w₂.2 := by simp [mul_assoc]
        _ = (u ^ w₁.1)⁻¹ * (u ^ w₂.1 * (v ^ w₁.2)⁻¹) * v ^ w₂.2 := by
              congr 1; congr 1; rw [← zpow_neg]; exact (hcomm.zpow_zpow w₂.1 (-w₁.2)).symm.eq
        _ = u ^ (-w₁.1 + w₂.1) * v ^ (-w₁.2 + w₂.2) := by
              rw [zpow_add, zpow_add, zpow_neg, zpow_neg]; simp [mul_assoc]
    exact inv_mul_eq_one.mp (heq.trans h0)
  map_one' := by
    change u ^ (0 : ℤ) * v ^ (0 : ℤ) = 1
    simp
  map_mul' x y := by
    obtain ⟨w₁, hw₁⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd x)
    obtain ⟨w₂, hw₂⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd y)
    have hx : x = Multiplicative.ofAdd (QuotientAddGroup.mk w₁) := by rw [hw₁, ofAdd_toAdd]
    have hy : y = Multiplicative.ofAdd (QuotientAddGroup.mk w₂) := by rw [hw₂, ofAdd_toAdd]
    subst hx; subst hy
    change u ^ (w₁.1 + w₂.1) * v ^ (w₁.2 + w₂.2) = (u ^ w₁.1 * v ^ w₁.2) * (u ^ w₂.1 * v ^ w₂.2)
    rw [zpow_add, zpow_add, mul_assoc (u ^ w₁.1), ← mul_assoc (u ^ w₂.1),
      (hcomm.zpow_zpow w₂.1 w₁.2).eq, mul_assoc, mul_assoc]

private theorem quotPairHom_ofAdd_mk {G : Type*} [Group G] (L : AddSubgroup (ℤ × ℤ)) (u v : G)
    (hcomm : Commute u v) (hL : ∀ w ∈ L, u ^ w.1 * v ^ w.2 = 1) (w : ℤ × ℤ) :
    quotPairHom L u v hcomm hL (Multiplicative.ofAdd (QuotientAddGroup.mk w)) =
      u ^ w.1 * v ^ w.2 := rfl

private theorem zpow_lattice_combination {G : Type*} [Group G] {u v : G} (hcomm : Commute u v)
    (a b c d x y : ℤ) :
    u ^ (x * a + y * c) * v ^ (x * b + y * d) =
      (u ^ a * v ^ b) ^ x * (u ^ c * v ^ d) ^ y := by
  calc u ^ (x * a + y * c) * v ^ (x * b + y * d)
      = (u ^ (a * x) * u ^ (c * y)) * (v ^ (b * x) * v ^ (d * y)) := by
          rw [← zpow_add, ← zpow_add]; congr 2 <;> ring
    _ = u ^ (a * x) * (u ^ (c * y) * v ^ (b * x)) * v ^ (d * y) := by simp [mul_assoc]
    _ = u ^ (a * x) * (v ^ (b * x) * u ^ (c * y)) * v ^ (d * y) := by
          rw [(hcomm.zpow_zpow (c * y) (b * x)).eq]
    _ = (u ^ a * v ^ b) ^ x * (u ^ c * v ^ d) ^ y := by
          rw [(hcomm.zpow_zpow a b).mul_zpow, (hcomm.zpow_zpow c d).mul_zpow,
            ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul]
          simp [mul_assoc]

private def zmodPowHom {G : Type*} [Group G] (n : ℕ) [NeZero n] (b : G) (hbn : b ^ n = 1) :
    Multiplicative (ZMod n) →* G where
  toFun g := b ^ (Multiplicative.toAdd g).val
  map_one' := by simp
  map_mul' g₁ g₂ := by
    calc b ^ (Multiplicative.toAdd (g₁ * g₂)).val
        = b ^ (((Multiplicative.toAdd g₁).val + (Multiplicative.toAdd g₂).val) % n) := by
            rw [toAdd_mul, ZMod.val_add]
      _ = b ^ (n * (((Multiplicative.toAdd g₁).val + (Multiplicative.toAdd g₂).val) / n) +
            ((Multiplicative.toAdd g₁).val + (Multiplicative.toAdd g₂).val) % n) := by
            rw [pow_add, pow_mul, hbn, one_pow, one_mul]
      _ = b ^ ((Multiplicative.toAdd g₁).val + (Multiplicative.toAdd g₂).val) := by
            rw [Nat.div_add_mod]
      _ = b ^ (Multiplicative.toAdd g₁).val * b ^ (Multiplicative.toAdd g₂).val := pow_add _ _ _

private theorem zmodPowHom_ofAdd {G : Type*} [Group G] (n : ℕ) [NeZero n] (b : G) (hbn : b ^ n = 1)
    (k : ZMod n) :
    zmodPowHom n b hbn (Multiplicative.ofAdd k) = b ^ k.val := rfl

private theorem semidirect_conj_compat {G : Type*} [Group G] (n : ℕ) [NeZero n]
    (L : AddSubgroup (ℤ × ℤ)) (rot : ((ℤ × ℤ) ⧸ L) ≃+ ((ℤ × ℤ) ⧸ L))
    {φ : Multiplicative (ZMod n) →* MulAut (Multiplicative ((ℤ × ℤ) ⧸ L))}
    (hφ : ∀ k : ZMod n, φ (Multiplicative.ofAdd k) =
      (AddEquiv.toMultiplicative rot : MulAut (Multiplicative ((ℤ × ℤ) ⧸ L))) ^ k.val)
    (u v b : G) (hcomm : Commute u v) (hL : ∀ w ∈ L, u ^ w.1 * v ^ w.2 = 1) (hbn : b ^ n = 1)
    (hrotU : quotPairHom L u v hcomm hL
      (Multiplicative.ofAdd (rot (QuotientAddGroup.mk (1, 0)))) = b * u * b⁻¹)
    (hrotV : quotPairHom L u v hcomm hL
      (Multiplicative.ofAdd (rot (QuotientAddGroup.mk (0, 1)))) = b * v * b⁻¹)
    (g : Multiplicative (ZMod n)) :
    (quotPairHom L u v hcomm hL).comp (φ g).toMonoidHom =
      (MulAut.conj (zmodPowHom n b hbn g)).toMonoidHom.comp (quotPairHom L u v hcomm hL) := by
  let fT := quotPairHom L u v hcomm hL
  let R : MulAut (Multiplicative ((ℤ × ℤ) ⧸ L)) := AddEquiv.toMultiplicative rot
  have hstep : ∀ x : Multiplicative ((ℤ × ℤ) ⧸ L), fT (R x) = MulAut.conj b (fT x) := by
    intro x
    obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd x)
    have hx : x = Multiplicative.ofAdd (QuotientAddGroup.mk w) := by rw [hw, ofAdd_toAdd]
    subst hx
    have hw_eq : (QuotientAddGroup.mk w : (ℤ × ℤ) ⧸ L) =
        w.1 • QuotientAddGroup.mk (1, 0) + w.2 • QuotientAddGroup.mk (0, 1) := by
      rw [← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_add]
      congr 1; ext <;> simp
    have hRx : R (Multiplicative.ofAdd (QuotientAddGroup.mk w)) =
        Multiplicative.ofAdd (rot (QuotientAddGroup.mk (1, 0))) ^ w.1 *
          Multiplicative.ofAdd (rot (QuotientAddGroup.mk (0, 1))) ^ w.2 := by
      change Multiplicative.ofAdd (rot (QuotientAddGroup.mk w)) = _
      rw [hw_eq, map_add, map_zsmul, map_zsmul, ofAdd_add, ofAdd_zsmul, ofAdd_zsmul]
    rw [hRx, map_mul, map_zpow, map_zpow, hrotU, hrotV]
    change (b * u * b⁻¹) ^ w.1 * (b * v * b⁻¹) ^ w.2 = b * fT (Multiplicative.ofAdd _) * b⁻¹
    rw [conj_zpow, conj_zpow, quotPairHom_ofAdd_mk]
    simp [mul_assoc]
  have hpow : ∀ (m : ℕ) (x : Multiplicative ((ℤ × ℤ) ⧸ L)),
      fT ((R ^ m) x) = ((MulAut.conj b) ^ m) (fT x) := by
    intro m
    induction m with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      rw [pow_succ', MulAut.mul_apply, hstep, ih, ← MulAut.mul_apply, ← pow_succ']
  obtain ⟨k, hk⟩ := Multiplicative.ofAdd.surjective g
  subst hk
  refine MonoidHom.ext fun x ↦ ?_
  change fT ((φ (Multiplicative.ofAdd k)) x) =
    MulAut.conj (zmodPowHom n b hbn (Multiplicative.ofAdd k)) (fT x)
  rw [hφ k, zmodPowHom_ofAdd, MonoidHom.map_pow MulAut.conj b k.val]
  exact hpow k.val x

private theorem semidirect_end_eq_id {n : ℕ} [NeZero n] {L : AddSubgroup (ℤ × ℤ)}
    {φ : Multiplicative (ZMod n) →* MulAut (Multiplicative ((ℤ × ℤ) ⧸ L))}
    (ψ : (Multiplicative ((ℤ × ℤ) ⧸ L) ⋊[φ] Multiplicative (ZMod n)) →*
      (Multiplicative ((ℤ × ℤ) ⧸ L) ⋊[φ] Multiplicative (ZMod n)))
    (hU : ψ (SemidirectProduct.inl (Multiplicative.ofAdd (QuotientAddGroup.mk (1, 0)))) =
      SemidirectProduct.inl (Multiplicative.ofAdd (QuotientAddGroup.mk (1, 0))))
    (hV : ψ (SemidirectProduct.inl (Multiplicative.ofAdd (QuotientAddGroup.mk (0, 1)))) =
      SemidirectProduct.inl (Multiplicative.ofAdd (QuotientAddGroup.mk (0, 1))))
    (hB : ψ (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod n))) =
      SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod n))) :
    ψ = MonoidHom.id _ := by
  refine MonoidHom.ext fun x ↦ ?_
  rw [← SemidirectProduct.inl_left_mul_inr_right x, map_mul, MonoidHom.id_apply]
  congr 1
  · obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd x.left)
    have hxl : x.left = Multiplicative.ofAdd (QuotientAddGroup.mk w) := by rw [hw, ofAdd_toAdd]
    have hw_eq : (QuotientAddGroup.mk w : (ℤ × ℤ) ⧸ L) =
        w.1 • QuotientAddGroup.mk (1, 0) + w.2 • QuotientAddGroup.mk (0, 1) := by
      rw [← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_add]
      congr 1; ext <;> simp
    rw [hxl, hw_eq, ofAdd_add, ofAdd_zsmul, ofAdd_zsmul, map_mul, map_zpow, map_zpow,
      map_mul, map_zpow, map_zpow, hU, hV]
  · obtain ⟨k, hk⟩ := Multiplicative.ofAdd.surjective x.right
    have hk_eq : k = k.val • (1 : ZMod n) := by simp
    rw [← hk, hk_eq, ofAdd_nsmul, map_pow, map_pow, hB]

/-! ### Part 1: Presentation Isomorphism for `{4,4}_{(s₁,s₂)}` -/

private theorem relations44_in_presentedGroup (s₁ s₂ : ℕ) :
    let a : PresentedGroup (relators44 s₁ s₂) := PresentedGroup.of 0
    let b : PresentedGroup (relators44 s₁ s₂) := PresentedGroup.of 1
    let u : PresentedGroup (relators44 s₁ s₂) := a * b⁻¹
    let v : PresentedGroup (relators44 s₁ s₂) := a⁻¹ * b
    b ^ 4 = 1 ∧ Commute u v ∧
      (∀ w ∈ squareLattice s₁ s₂, u ^ w.1 * v ^ w.2 = 1) ∧
      b * u * b⁻¹ = v ∧ b * v * b⁻¹ = u⁻¹ := by
  intro a b u v
  have ha4 : a ^ 4 = 1 :=
    presentedGroup_of_two_rels (Set.mem_insert (genA ^ 4) _)
  have hb4 : b ^ 4 = 1 :=
    presentedGroup_of_two_rels (Set.mem_insert_of_mem _ (Set.mem_insert (genB ^ 4) _))
  have hab2 : (a * b) ^ 2 = 1 :=
    presentedGroup_of_two_rels
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert ((genA * genB) ^ 2) _)))
  have htrans : u ^ s₁ * v ^ s₂ = 1 :=
    presentedGroup_of_two_rels
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_singleton _))))
  have hab_eq : b⁻¹ * a⁻¹ = a * b := by
    rw [← mul_inv_rev]; exact (eq_inv_of_mul_eq_one_left (by simpa [sq] using hab2)).symm
  have hba_eq : b * a = a⁻¹ * b⁻¹ := by
    have h1 : a * (b * a * b) = 1 := by simpa [sq, mul_assoc] using hab2
    exact eq_mul_inv_of_mul_eq (eq_inv_of_mul_eq_one_right h1)
  have ha2_inv : (a ^ 2)⁻¹ = a ^ 2 := by
    rw [inv_eq_iff_mul_eq_one, ← pow_add]; exact ha4
  have hb2_inv : (b ^ 2)⁻¹ = b ^ 2 := by
    rw [inv_eq_iff_mul_eq_one, ← pow_add]; exact hb4
  have hcomm : Commute u v := by
    change u * v = v * u
    have huv : u * v = a ^ 2 * b ^ 2 := by
      calc a * b⁻¹ * (a⁻¹ * b) = a * (b⁻¹ * a⁻¹) * b := by simp [mul_assoc]
        _ = a * (a * b) * b := by rw [hab_eq]
        _ = a ^ 2 * b ^ 2 := by simp [sq, mul_assoc]
    have hvu : v * u = a ^ 2 * b ^ 2 := by
      calc a⁻¹ * b * (a * b⁻¹) = a⁻¹ * (b * a) * b⁻¹ := by simp [mul_assoc]
        _ = a⁻¹ * (a⁻¹ * b⁻¹) * b⁻¹ := by rw [hba_eq]
        _ = (a ^ 2)⁻¹ * (b ^ 2)⁻¹ := by simp [sq, mul_inv_rev, mul_assoc]
        _ = a ^ 2 * b ^ 2 := by rw [ha2_inv, hb2_inv]
    rw [huv, hvu]
  have hb_inv_u : b⁻¹ * u * b = v⁻¹ := by
    change b⁻¹ * (a * b⁻¹) * b = (a⁻¹ * b)⁻¹
    simp [mul_inv_rev, mul_assoc]
  have hb_inv_v : b⁻¹ * v * b = u := by
    have hb3 : b * b * b = b⁻¹ := by
      rw [eq_inv_iff_mul_eq_one]; simpa [pow_succ, mul_assoc] using hb4
    calc b⁻¹ * (a⁻¹ * b) * b = (b⁻¹ * a⁻¹) * b * b := by simp [mul_assoc]
      _ = (a * b) * b * b := by rw [hab_eq]
      _ = a * (b * b * b) := by simp [mul_assoc]
      _ = a * b⁻¹ := by rw [hb3]
  have hbu : b * u * b⁻¹ = v := by
    calc b * u * b⁻¹ = b * (b⁻¹ * v * b) * b⁻¹ := by rw [hb_inv_v]
      _ = v := by simp [mul_assoc]
  have hbv : b * v * b⁻¹ = u⁻¹ := by
    have h1 : b * v⁻¹ * b⁻¹ = u := by
      calc b * v⁻¹ * b⁻¹ = b * (b⁻¹ * u * b) * b⁻¹ := by rw [hb_inv_u]
        _ = u := by simp [mul_assoc]
    calc b * v * b⁻¹ = (b * v⁻¹ * b⁻¹)⁻¹ := by simp [mul_inv_rev, mul_assoc]
      _ = u⁻¹ := by rw [h1]
  have hlat2 : u ^ (-(s₂ : ℤ)) * v ^ (s₁ : ℤ) = 1 := by
    let c := MulAut.conj b⁻¹
    have hc1 := congrArg c htrans
    simp only [map_one, map_mul, map_pow, c, MulAut.conj_apply, inv_inv, hb_inv_u,
      hb_inv_v] at hc1
    have hc2 : v ^ (-(s₁ : ℤ)) * u ^ (s₂ : ℤ) = 1 := by simpa [zpow_neg] using hc1
    have hc3 := congrArg Inv.inv hc2
    simp only [inv_one, mul_inv_rev, ← zpow_neg, neg_neg] at hc3
    exact hc3
  refine ⟨hb4, hcomm, ?_, hbu, hbv⟩
  intro w hw
  rcases mem_squareLattice_iff.mp hw with ⟨x, y, rfl⟩
  have hcomb := zpow_lattice_combination hcomm (s₁ : ℤ) (s₂ : ℤ) (-(s₂ : ℤ)) (s₁ : ℤ) x y
  rw [zpow_natCast, zpow_natCast, htrans, hlat2, one_zpow, one_zpow, one_mul] at hcomb
  change u ^ (x * (s₁ : ℤ) - y * (s₂ : ℤ)) * v ^ (x * (s₂ : ℤ) + y * (s₁ : ℤ)) = 1
  rwa [sub_eq_add_neg, ← mul_neg]

private def ofModel44 (s₁ s₂ : ℕ) : Model44 s₁ s₂ →* PresentedGroup (relators44 s₁ s₂) :=
  let a : PresentedGroup (relators44 s₁ s₂) := PresentedGroup.of 0
  let b : PresentedGroup (relators44 s₁ s₂) := PresentedGroup.of 1
  let u : PresentedGroup (relators44 s₁ s₂) := a * b⁻¹
  let v : PresentedGroup (relators44 s₁ s₂) := a⁻¹ * b
  have h := relations44_in_presentedGroup s₁ s₂
  SemidirectProduct.lift
    (quotPairHom (squareLattice s₁ s₂) u v h.2.1 h.2.2.1)
    (zmodPowHom 4 b h.1)
    (semidirect_conj_compat 4 (squareLattice s₁ s₂) (sqRot s₁ s₂) (sqPhi_ofAdd s₁ s₂)
      u v b h.2.1 h.2.2.1 h.1
      (by
        change quotPairHom (squareLattice s₁ s₂) u v h.2.1 h.2.2.1
          (Multiplicative.ofAdd (QuotientAddGroup.mk (0, 1))) = b * u * b⁻¹
        rw [quotPairHom_ofAdd_mk, zpow_zero, zpow_one, one_mul]
        exact h.2.2.2.1.symm)
      (by
        change quotPairHom (squareLattice s₁ s₂) u v h.2.1 h.2.2.1
          (Multiplicative.ofAdd (QuotientAddGroup.mk (-1, 0))) = b * v * b⁻¹
        rw [quotPairHom_ofAdd_mk, zpow_neg, zpow_one, zpow_zero, mul_one]
        exact h.2.2.2.2.symm))

/-- Explicit multiplicative isomorphism between the two-generator presentation of the rotational
group of `{4,4}_{(s₁,s₂)}` and the semidirect product model `Model44 s₁ s₂`. -/
def presentedGroup44EquivModel44 (s₁ s₂ : ℕ) :
    PresentedGroup (relators44 s₁ s₂) ≃* Model44 s₁ s₂ :=
  let toM : PresentedGroup (relators44 s₁ s₂) →* Model44 s₁ s₂ :=
    PresentedGroup.toGroup (f := finTwoPair (model44A s₁ s₂) (model44B s₁ s₂)) fun r hr ↦ by
      rcases hr with rfl | rfl | rfl | hr4
      · simp [finTwoPair, genA, model44A_pow_four]
      · simp [finTwoPair, genB, model44B_pow_four]
      · simp [finTwoPair, genA, genB, model44A_mul_model44B_sq]
      · rw [Set.mem_singleton_iff] at hr4; subst hr4
        simp [finTwoPair, genA, genB, model44A_mul_model44B_inv, model44A_inv_mul_model44B,
          model44U_pow_mul_model44V_pow]
  have hU44 : model44U s₁ s₂ =
      SemidirectProduct.inl (Multiplicative.ofAdd (QuotientAddGroup.mk (1, 0))) := rfl
  have hV44 : model44V s₁ s₂ =
      SemidirectProduct.inl (Multiplicative.ofAdd (QuotientAddGroup.mk (0, 1))) := rfl
  have hB44 : model44B s₁ s₂ = SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 4)) := rfl
  have hA44 : model44A s₁ s₂ = model44U s₁ s₂ * model44B s₁ s₂ := rfl
  MonoidHom.toMulEquiv toM (ofModel44 s₁ s₂)
    (PresentedGroup.ext fun i ↦ by
      have hv1 : (1 : ZMod 4).val = 1 := rfl
      fin_cases i
      · change ofModel44 s₁ s₂ (model44A s₁ s₂) = PresentedGroup.of 0
        rw [hA44, hU44, hB44]
        simp [ofModel44, quotPairHom_ofAdd_mk, zmodPowHom_ofAdd, hv1]
      · change ofModel44 s₁ s₂ (model44B s₁ s₂) = PresentedGroup.of 1
        rw [hB44]
        simp [ofModel44, zmodPowHom_ofAdd, hv1])
    (semidirect_end_eq_id _
      (by
        change toM (ofModel44 s₁ s₂ (model44U s₁ s₂)) = model44U s₁ s₂
        rw [hU44]
        simpa [ofModel44, quotPairHom_ofAdd_mk, toM, finTwoPair, model44A_mul_model44B_inv]
          using hU44)
      (by
        change toM (ofModel44 s₁ s₂ (model44V s₁ s₂)) = model44V s₁ s₂
        rw [hV44]
        simpa [ofModel44, quotPairHom_ofAdd_mk, toM, finTwoPair, model44A_inv_mul_model44B]
          using hV44)
      (by
        have hv1 : (1 : ZMod 4).val = 1 := rfl
        change toM (ofModel44 s₁ s₂ (model44B s₁ s₂)) = model44B s₁ s₂
        rw [hB44]
        simpa [ofModel44, zmodPowHom_ofAdd, toM, finTwoPair, hv1] using hB44))

@[simp] theorem presentedGroup44EquivModel44_of_zero (s₁ s₂ : ℕ) :
    presentedGroup44EquivModel44 s₁ s₂ (PresentedGroup.of 0) = model44A s₁ s₂ := by
  rw [presentedGroup44EquivModel44, MonoidHom.toMulEquiv_apply, PresentedGroup.toGroup.of]
  rfl

@[simp] theorem presentedGroup44EquivModel44_of_one (s₁ s₂ : ℕ) :
    presentedGroup44EquivModel44 s₁ s₂ (PresentedGroup.of 1) = model44B s₁ s₂ := by
  rw [presentedGroup44EquivModel44, MonoidHom.toMulEquiv_apply, PresentedGroup.toGroup.of]
  rfl

/-- The faithful transitive permutation degrees of `PresentedGroup (relators44 s₁ s₂)` coincide
with those of `Model44 s₁ s₂`. -/
theorem faithfulTransitiveDegrees_presentedGroup44 (s₁ s₂ : ℕ) :
    faithfulTransitiveDegrees (PresentedGroup (relators44 s₁ s₂)) =
      faithfulTransitiveDegrees (Model44 s₁ s₂) :=
  faithfulTransitiveDegrees_eq_of_mulEquiv (presentedGroup44EquivModel44 s₁ s₂)

/-! ### Part 2: Presentation Isomorphisms for `{3,6}_{(s₁,s₂)}` and `{6,3}_{(s₁,s₂)}` -/

private theorem relations36_in_presentedGroup (s₁ s₂ : ℕ) :
    let a : PresentedGroup (relators36 s₁ s₂) := PresentedGroup.of 0
    let b : PresentedGroup (relators36 s₁ s₂) := PresentedGroup.of 1
    let u : PresentedGroup (relators36 s₁ s₂) := a * b ^ (-2 : ℤ)
    let v : PresentedGroup (relators36 s₁ s₂) := a⁻¹ * b ^ 2
    b ^ 6 = 1 ∧ Commute u v ∧
      (∀ w ∈ hexLattice s₁ s₂, u ^ w.1 * v ^ w.2 = 1) ∧
      b * u * b⁻¹ = v ∧ b * v * b⁻¹ = u⁻¹ * v := by
  intro a b u v
  have ha3 : a ^ 3 = 1 :=
    presentedGroup_of_two_rels (Set.mem_insert (genA ^ 3) _)
  have hb6 : b ^ 6 = 1 :=
    presentedGroup_of_two_rels (Set.mem_insert_of_mem _ (Set.mem_insert (genB ^ 6) _))
  have hab2 : (a * b) ^ 2 = 1 :=
    presentedGroup_of_two_rels
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert ((genA * genB) ^ 2) _)))
  have htrans : u ^ s₁ * v ^ s₂ = 1 :=
    presentedGroup_of_two_rels
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_singleton _))))
  have hab_eq : b⁻¹ * a⁻¹ = a * b := by
    rw [← mul_inv_rev]; exact (eq_inv_of_mul_eq_one_left (by simpa [sq] using hab2)).symm
  have hba_eq : b * a = a⁻¹ * b⁻¹ := by
    have h1 : a * (b * a * b) = 1 := by simpa [sq, mul_assoc] using hab2
    exact eq_mul_inv_of_mul_eq (eq_inv_of_mul_eq_one_right h1)
  have ha_sq : a ^ 2 = a⁻¹ := by
    rw [eq_inv_iff_mul_eq_one]; simpa [pow_succ, mul_assoc] using ha3
  have ha_eq : a = a⁻¹ * a⁻¹ := by
    calc a = (a ^ 2)⁻¹ := by rw [ha_sq, inv_inv]
      _ = a⁻¹ * a⁻¹ := by simp [sq, mul_inv_rev]
  have hb4_eq : b ^ 4 = b ^ (-2 : ℤ) := by
    rw [zpow_neg, zpow_ofNat, eq_inv_iff_mul_eq_one, ← pow_add]; exact hb6
  have hb3_inv : b ^ (-3 : ℤ) = b ^ 3 := by
    rw [zpow_neg, zpow_ofNat, inv_eq_iff_mul_eq_one, ← pow_add]; exact hb6
  have haba : a * b⁻¹ * a = a⁻¹ * b * a⁻¹ := by
    have haba_inv : a⁻¹ * b⁻¹ * a⁻¹ = b := by
      have h1 : a * b * a = b⁻¹ := by
        have h0 : a * b * (a * b) = 1 := by simpa [sq] using hab2
        exact eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using h0)
      calc a⁻¹ * b⁻¹ * a⁻¹ = (a * b * a)⁻¹ := by simp [mul_inv_rev, mul_assoc]
        _ = b := by rw [h1, inv_inv]
    calc a * b⁻¹ * a = (a⁻¹ * a⁻¹) * b⁻¹ * (a⁻¹ * a⁻¹) := by rw [← ha_eq]
      _ = a⁻¹ * (a⁻¹ * b⁻¹ * a⁻¹) * a⁻¹ := by simp [mul_assoc]
      _ = a⁻¹ * b * a⁻¹ := by rw [haba_inv]
  have hcomm : Commute u v := by
    change u * v = v * u
    have huv : u * v = (a * b⁻¹ * a) * b ^ 3 := by
      calc a * b ^ (-2 : ℤ) * (a⁻¹ * b ^ 2)
          = a * b⁻¹ * (b⁻¹ * a⁻¹) * (b * b) := by
              simp [zpow_neg, zpow_ofNat, sq, mul_assoc]
        _ = a * b⁻¹ * (a * b) * (b * b) := by rw [hab_eq]
        _ = (a * b⁻¹ * a) * b ^ 3 := by simp [pow_succ, mul_assoc]
    have hvu : v * u = (a⁻¹ * b * a⁻¹) * b ^ (-3 : ℤ) := by
      calc a⁻¹ * b ^ 2 * (a * b ^ (-2 : ℤ))
          = a⁻¹ * b * (b * a) * (b⁻¹ * b⁻¹) := by
              simp [zpow_neg, zpow_ofNat, sq, mul_assoc]
        _ = a⁻¹ * b * (a⁻¹ * b⁻¹) * (b⁻¹ * b⁻¹) := by rw [hba_eq]
        _ = (a⁻¹ * b * a⁻¹) * b ^ (-3 : ℤ) := by
              simp [zpow_neg, pow_succ, mul_assoc]
    rw [huv, hvu, haba, hb3_inv]
  have hb_inv_v : b⁻¹ * v * b = u := by
    calc b⁻¹ * (a⁻¹ * b ^ 2) * b = (b⁻¹ * a⁻¹) * b ^ 3 := by
          simp [pow_succ, mul_assoc]
      _ = (a * b) * b ^ 3 := by rw [hab_eq]
      _ = a * b ^ 4 := by simp [pow_succ, mul_assoc]
      _ = a * b ^ (-2 : ℤ) := by rw [hb4_eq]
  have hb_inv_u : b⁻¹ * u * b = u * v⁻¹ := by
    have h1 : b⁻¹ * u * b = b⁻¹ * a * b⁻¹ := by
      calc b⁻¹ * (a * b ^ (-2 : ℤ)) * b
          = b⁻¹ * a * (b⁻¹ * b⁻¹) * b := by simp [zpow_neg, zpow_ofNat, sq, mul_assoc]
        _ = b⁻¹ * a * b⁻¹ := by simp [mul_assoc]
    have h2 : v⁻¹ * u = b⁻¹ * a * b⁻¹ := by
      calc (a⁻¹ * b ^ 2)⁻¹ * (a * b ^ (-2 : ℤ))
          = (b⁻¹ * b⁻¹) * (a * a) * (b⁻¹ * b⁻¹) := by
              simp [zpow_neg, zpow_ofNat, sq, mul_inv_rev, mul_assoc]
        _ = b⁻¹ * (b⁻¹ * a⁻¹) * b⁻¹ * b⁻¹ := by
              rw [← sq a, ha_sq]; simp [mul_assoc]
        _ = b⁻¹ * (a * b) * b⁻¹ * b⁻¹ := by rw [hab_eq]
        _ = b⁻¹ * a * b⁻¹ := by simp [mul_assoc]
    rw [h1, ← h2, (hcomm.inv_right).eq]
  have hbu : b * u * b⁻¹ = v := by
    calc b * u * b⁻¹ = b * (b⁻¹ * v * b) * b⁻¹ := by rw [hb_inv_v]
      _ = v := by simp [mul_assoc]
  have hbv : b * v * b⁻¹ = u⁻¹ * v := by
    have h1 : b * (u * v⁻¹) * b⁻¹ = u := by
      calc b * (u * v⁻¹) * b⁻¹ = b * (b⁻¹ * u * b) * b⁻¹ := by rw [hb_inv_u]
        _ = u := by simp [mul_assoc]
    have h2 : (b * u * b⁻¹) * (b * v * b⁻¹)⁻¹ = u := by
      simpa [mul_assoc] using h1
    rw [hbu] at h2
    have h3 : (b * v * b⁻¹)⁻¹ = v⁻¹ * u := inv_mul_eq_iff_eq_mul.mp (by simpa [mul_assoc] using h2)
    calc b * v * b⁻¹ = ((b * v * b⁻¹)⁻¹)⁻¹ := (inv_inv _).symm
      _ = (v⁻¹ * u)⁻¹ := by rw [h3]
      _ = u⁻¹ * v := by simp [mul_inv_rev]
  have hlat2 : u ^ (-(s₂ : ℤ)) * v ^ ((s₁ : ℤ) + (s₂ : ℤ)) = 1 := by
    let c := MulAut.conj b⁻¹
    have hc1 := congrArg c htrans
    simp only [map_one, map_mul, map_pow, c, MulAut.conj_apply, inv_inv, hb_inv_u,
      hb_inv_v] at hc1
    have hc1' : u ^ ((s₁ : ℤ) + (s₂ : ℤ)) * v ^ (-(s₁ : ℤ)) = 1 := by
      have hl := zpow_lattice_combination hcomm 1 (-1) 1 0 (s₁ : ℤ) (s₂ : ℤ)
      have he1 : (s₁ : ℤ) * 1 + (s₂ : ℤ) * 1 = (s₁ : ℤ) + (s₂ : ℤ) := by ring
      have he2 : (s₁ : ℤ) * (-1) + (s₂ : ℤ) * 0 = -(s₁ : ℤ) := by ring
      rw [he1, he2] at hl
      rw [hl]
      simpa only [zpow_one, zpow_neg, zpow_zero, mul_one, zpow_natCast] using hc1
    have hc2 := congrArg c hc1'
    simp only [map_one, map_mul, map_zpow, c, MulAut.conj_apply, inv_inv, hb_inv_u,
      hb_inv_v] at hc2
    have hc2' : u ^ (s₂ : ℤ) * v ^ (-((s₁ : ℤ) + (s₂ : ℤ))) = 1 := by
      have hl := zpow_lattice_combination hcomm 1 (-1) 1 0 ((s₁ : ℤ) + (s₂ : ℤ)) (-(s₁ : ℤ))
      have he1 : ((s₁ : ℤ) + (s₂ : ℤ)) * 1 + -(s₁ : ℤ) * 1 = (s₂ : ℤ) := by ring
      have he2 : ((s₁ : ℤ) + (s₂ : ℤ)) * (-1) + -(s₁ : ℤ) * 0 = -((s₁ : ℤ) + (s₂ : ℤ)) := by ring
      rw [he1, he2] at hl
      rw [hl]
      simpa only [zpow_one, zpow_neg, zpow_zero, mul_one] using hc2
    have hc3 := congrArg Inv.inv hc2'
    simp only [inv_one, mul_inv_rev, ← zpow_neg, neg_neg] at hc3
    exact (hcomm.zpow_zpow _ _).eq.trans hc3
  refine ⟨hb6, hcomm, ?_, hbu, hbv⟩
  intro w hw
  rcases mem_hexLattice_iff.mp hw with ⟨x, y, rfl⟩
  have hcomb :=
    zpow_lattice_combination hcomm (s₁ : ℤ) (s₂ : ℤ) (-(s₂ : ℤ)) ((s₁ : ℤ) + (s₂ : ℤ)) x y
  rw [zpow_natCast, zpow_natCast, htrans, hlat2, one_zpow, one_zpow, one_mul] at hcomb
  change u ^ (x * (s₁ : ℤ) - y * (s₂ : ℤ)) * v ^ (x * (s₂ : ℤ) + y * ((s₁ : ℤ) + (s₂ : ℤ))) = 1
  rwa [sub_eq_add_neg, ← mul_neg]

private def ofModel36 (s₁ s₂ : ℕ) : Model36 s₁ s₂ →* PresentedGroup (relators36 s₁ s₂) :=
  let a : PresentedGroup (relators36 s₁ s₂) := PresentedGroup.of 0
  let b : PresentedGroup (relators36 s₁ s₂) := PresentedGroup.of 1
  let u : PresentedGroup (relators36 s₁ s₂) := a * b ^ (-2 : ℤ)
  let v : PresentedGroup (relators36 s₁ s₂) := a⁻¹ * b ^ 2
  have h := relations36_in_presentedGroup s₁ s₂
  SemidirectProduct.lift
    (quotPairHom (hexLattice s₁ s₂) u v h.2.1 h.2.2.1)
    (zmodPowHom 6 b h.1)
    (semidirect_conj_compat 6 (hexLattice s₁ s₂) (hexRot6 s₁ s₂) (hexPhi6_ofAdd s₁ s₂)
      u v b h.2.1 h.2.2.1 h.1
      (by
        change quotPairHom (hexLattice s₁ s₂) u v h.2.1 h.2.2.1
          (Multiplicative.ofAdd (QuotientAddGroup.mk (0, 1))) = b * u * b⁻¹
        rw [quotPairHom_ofAdd_mk, zpow_zero, zpow_one, one_mul]
        exact h.2.2.2.1.symm)
      (by
        change quotPairHom (hexLattice s₁ s₂) u v h.2.1 h.2.2.1
          (Multiplicative.ofAdd (QuotientAddGroup.mk (-1, 1))) = b * v * b⁻¹
        rw [quotPairHom_ofAdd_mk, zpow_neg, zpow_one, zpow_one]
        exact h.2.2.2.2.symm))

/-- Explicit multiplicative isomorphism between the two-generator presentation of the rotational
group of `{3,6}_{(s₁,s₂)}` and the semidirect product model `Model36 s₁ s₂`. -/
def presentedGroup36EquivModel36 (s₁ s₂ : ℕ) :
    PresentedGroup (relators36 s₁ s₂) ≃* Model36 s₁ s₂ :=
  let toM : PresentedGroup (relators36 s₁ s₂) →* Model36 s₁ s₂ :=
    PresentedGroup.toGroup (f := finTwoPair (model36A s₁ s₂) (model36B s₁ s₂)) fun r hr ↦ by
      rcases hr with rfl | rfl | rfl | hr4
      · simp only [finTwoPair, genA, map_pow, FreeGroup.lift_apply_of, model36A_pow_three]
      · simp only [finTwoPair, genB, map_pow, FreeGroup.lift_apply_of, model36B_pow_six]
      · simp only [finTwoPair, genA, genB, map_pow, map_mul, FreeGroup.lift_apply_of,
          model36A_mul_model36B_sq]
      · rw [Set.mem_singleton_iff] at hr4; subst hr4
        simp only [finTwoPair, genA, genB, map_mul, map_pow, map_inv, map_zpow,
          FreeGroup.lift_apply_of, model36A_mul_model36B_zpow_neg_two,
          model36A_inv_mul_model36B_sq, model36U_pow_mul_model36V_pow]
  have hU36 : model36U s₁ s₂ =
      SemidirectProduct.inl (Multiplicative.ofAdd (QuotientAddGroup.mk (1, 0))) := rfl
  have hV36 : model36V s₁ s₂ =
      SemidirectProduct.inl (Multiplicative.ofAdd (QuotientAddGroup.mk (0, 1))) := rfl
  have hB36 : model36B s₁ s₂ = SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 6)) := rfl
  have hA36 : model36A s₁ s₂ = model36U s₁ s₂ * model36B s₁ s₂ ^ 2 := rfl
  MonoidHom.toMulEquiv toM (ofModel36 s₁ s₂)
    (PresentedGroup.ext fun i ↦ by
      have hv1 : (1 : ZMod 6).val = 1 := rfl
      fin_cases i
      · change ofModel36 s₁ s₂ (model36A s₁ s₂) = PresentedGroup.of 0
        rw [hA36, hU36, hB36]
        simp [ofModel36, quotPairHom_ofAdd_mk, zmodPowHom_ofAdd, hv1, sq, mul_assoc]
      · change ofModel36 s₁ s₂ (model36B s₁ s₂) = PresentedGroup.of 1
        rw [hB36]
        simp [ofModel36, zmodPowHom_ofAdd, hv1])
    (semidirect_end_eq_id _
      (by
        change toM (ofModel36 s₁ s₂ (model36U s₁ s₂)) = model36U s₁ s₂
        rw [hU36]
        simp only [ofModel36, SemidirectProduct.lift_inl, quotPairHom_ofAdd_mk,
          zpow_one, zpow_zero, mul_one, map_mul, map_zpow, toM, PresentedGroup.toGroup.of,
          finTwoPair, model36A_mul_model36B_zpow_neg_two]
        exact hU36)
      (by
        change toM (ofModel36 s₁ s₂ (model36V s₁ s₂)) = model36V s₁ s₂
        rw [hV36]
        simpa [ofModel36, quotPairHom_ofAdd_mk, toM, finTwoPair, model36A_inv_mul_model36B_sq]
          using hV36)
      (by
        have hv1 : (1 : ZMod 6).val = 1 := rfl
        change toM (ofModel36 s₁ s₂ (model36B s₁ s₂)) = model36B s₁ s₂
        rw [hB36]
        simpa [ofModel36, zmodPowHom_ofAdd, toM, finTwoPair, hv1] using hB36))

@[simp] theorem presentedGroup36EquivModel36_of_zero (s₁ s₂ : ℕ) :
    presentedGroup36EquivModel36 s₁ s₂ (PresentedGroup.of 0) = model36A s₁ s₂ := by
  rw [presentedGroup36EquivModel36, MonoidHom.toMulEquiv_apply, PresentedGroup.toGroup.of]
  rfl

@[simp] theorem presentedGroup36EquivModel36_of_one (s₁ s₂ : ℕ) :
    presentedGroup36EquivModel36 s₁ s₂ (PresentedGroup.of 1) = model36B s₁ s₂ := by
  rw [presentedGroup36EquivModel36, MonoidHom.toMulEquiv_apply, PresentedGroup.toGroup.of]
  rfl

/-- Duality isomorphism `PresentedGroup (relators63 s₁ s₂) ≃* PresentedGroup (relators36 s₁ s₂)`
interchanging the two rotation generators `0 ↔ 1`. -/
def presentedGroup63EquivPresentedGroup36 (s₁ s₂ : ℕ) :
    PresentedGroup (relators63 s₁ s₂) ≃* PresentedGroup (relators36 s₁ s₂) :=
  let to36 : PresentedGroup (relators63 s₁ s₂) →* PresentedGroup (relators36 s₁ s₂) :=
    PresentedGroup.toGroup
      (f := finTwoPair (PresentedGroup.of 1) (PresentedGroup.of 0)) fun r hr ↦ by
      have ha3 : (PresentedGroup.of 0 : PresentedGroup (relators36 s₁ s₂)) ^ 3 = 1 :=
        presentedGroup_of_two_rels (Set.mem_insert (genA ^ 3) _)
      have hb6 : (PresentedGroup.of 1 : PresentedGroup (relators36 s₁ s₂)) ^ 6 = 1 :=
        presentedGroup_of_two_rels (Set.mem_insert_of_mem _ (Set.mem_insert (genB ^ 6) _))
      have hab2 : ((PresentedGroup.of 0 : PresentedGroup (relators36 s₁ s₂)) *
          PresentedGroup.of 1) ^ 2 = 1 :=
        presentedGroup_of_two_rels
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
            (Set.mem_insert ((genA * genB) ^ 2) _)))
      have htr : ((PresentedGroup.of 0 : PresentedGroup (relators36 s₁ s₂)) *
            (PresentedGroup.of 1) ^ (-2 : ℤ)) ^ s₁ *
          ((PresentedGroup.of 0)⁻¹ * (PresentedGroup.of 1) ^ 2) ^ s₂ = 1 :=
        presentedGroup_of_two_rels
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
            (Set.mem_singleton _))))
      rcases hr with rfl | rfl | rfl | hr4
      · simpa [finTwoPair, genA] using hb6
      · simpa [finTwoPair, genB] using ha3
      · simp only [genA, genB, map_pow, map_mul, FreeGroup.lift_apply_of, finTwoPair]
        have hba2 : ((PresentedGroup.of 1 : PresentedGroup (relators36 s₁ s₂)) *
            PresentedGroup.of 0) ^ 2 =
            (PresentedGroup.of 0)⁻¹ *
              ((PresentedGroup.of 0 * PresentedGroup.of 1) ^ 2) * PresentedGroup.of 0 := by
          simp [sq, mul_assoc]
        rw [hba2, hab2, mul_one, inv_mul_cancel]
      · rw [Set.mem_singleton_iff] at hr4; subst hr4
        simpa [finTwoPair, genA, genB] using htr
  let to63 : PresentedGroup (relators36 s₁ s₂) →* PresentedGroup (relators63 s₁ s₂) :=
    PresentedGroup.toGroup
      (f := finTwoPair (PresentedGroup.of 1) (PresentedGroup.of 0)) fun r hr ↦ by
      have ha6 : (PresentedGroup.of 0 : PresentedGroup (relators63 s₁ s₂)) ^ 6 = 1 :=
        presentedGroup_of_two_rels (Set.mem_insert (genA ^ 6) _)
      have hb3 : (PresentedGroup.of 1 : PresentedGroup (relators63 s₁ s₂)) ^ 3 = 1 :=
        presentedGroup_of_two_rels (Set.mem_insert_of_mem _ (Set.mem_insert (genB ^ 3) _))
      have hab2 : ((PresentedGroup.of 0 : PresentedGroup (relators63 s₁ s₂)) *
          PresentedGroup.of 1) ^ 2 = 1 :=
        presentedGroup_of_two_rels
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
            (Set.mem_insert ((genA * genB) ^ 2) _)))
      have htr : ((PresentedGroup.of 1 : PresentedGroup (relators63 s₁ s₂)) *
            (PresentedGroup.of 0) ^ (-2 : ℤ)) ^ s₁ *
          ((PresentedGroup.of 1)⁻¹ * (PresentedGroup.of 0) ^ 2) ^ s₂ = 1 :=
        presentedGroup_of_two_rels
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
            (Set.mem_singleton _))))
      rcases hr with rfl | rfl | rfl | hr4
      · simpa [finTwoPair, genA] using hb3
      · simpa [finTwoPair, genB] using ha6
      · simp only [genA, genB, map_pow, map_mul, FreeGroup.lift_apply_of, finTwoPair]
        have hba2 : ((PresentedGroup.of 1 : PresentedGroup (relators63 s₁ s₂)) *
            PresentedGroup.of 0) ^ 2 =
            (PresentedGroup.of 0)⁻¹ *
              ((PresentedGroup.of 0 * PresentedGroup.of 1) ^ 2) * PresentedGroup.of 0 := by
          simp [sq, mul_assoc]
        rw [hba2, hab2, mul_one, inv_mul_cancel]
      · rw [Set.mem_singleton_iff] at hr4; subst hr4
        simpa [finTwoPair, genA, genB] using htr
  MonoidHom.toMulEquiv to36 to63
    (PresentedGroup.ext fun i ↦ by fin_cases i <;> simp [to36, to63, finTwoPair])
    (PresentedGroup.ext fun i ↦ by fin_cases i <;> simp [to36, to63, finTwoPair])

/-- Explicit multiplicative isomorphism between the two-generator presentation of the rotational
group of `{6,3}_{(s₁,s₂)}` and `Model36 s₁ s₂`. -/
def presentedGroup63EquivModel36 (s₁ s₂ : ℕ) :
    PresentedGroup (relators63 s₁ s₂) ≃* Model36 s₁ s₂ :=
  (presentedGroup63EquivPresentedGroup36 s₁ s₂).trans (presentedGroup36EquivModel36 s₁ s₂)

/-- The faithful transitive permutation degrees of `PresentedGroup (relators36 s₁ s₂)` coincide
with those of `Model36 s₁ s₂`. -/
theorem faithfulTransitiveDegrees_presentedGroup36 (s₁ s₂ : ℕ) :
    faithfulTransitiveDegrees (PresentedGroup (relators36 s₁ s₂)) =
      faithfulTransitiveDegrees (Model36 s₁ s₂) :=
  faithfulTransitiveDegrees_eq_of_mulEquiv (presentedGroup36EquivModel36 s₁ s₂)

/-- The faithful transitive permutation degrees of `PresentedGroup (relators63 s₁ s₂)` coincide
with those of `Model36 s₁ s₂`. -/
theorem faithfulTransitiveDegrees_presentedGroup63 (s₁ s₂ : ℕ) :
    faithfulTransitiveDegrees (PresentedGroup (relators63 s₁ s₂)) =
      faithfulTransitiveDegrees (Model36 s₁ s₂) :=
  faithfulTransitiveDegrees_eq_of_mulEquiv (presentedGroup63EquivModel36 s₁ s₂)

/-! ### Part 3: Presentation Isomorphism for `(3,3,3)_{(s₁,s₂)}` -/

private theorem relations333_in_presentedGroup (s₁ s₂ : ℕ) :
    let a : PresentedGroup (relators333 s₁ s₂) := PresentedGroup.of 0
    let b : PresentedGroup (relators333 s₁ s₂) := PresentedGroup.of 1
    let u : PresentedGroup (relators333 s₁ s₂) := a * b⁻¹
    let v : PresentedGroup (relators333 s₁ s₂) := a⁻¹ * b
    b ^ 3 = 1 ∧ Commute u v ∧
      (∀ w ∈ hexLattice s₁ s₂, u ^ w.1 * v ^ w.2 = 1) ∧
      b * u * b⁻¹ = u⁻¹ * v ∧ b * v * b⁻¹ = u⁻¹ := by
  intro a b u v
  have ha3 : a ^ 3 = 1 :=
    presentedGroup_of_two_rels (Set.mem_insert (genA ^ 3) _)
  have hb3 : b ^ 3 = 1 :=
    presentedGroup_of_two_rels (Set.mem_insert_of_mem _ (Set.mem_insert (genB ^ 3) _))
  have hab3 : (a * b) ^ 3 = 1 :=
    presentedGroup_of_two_rels
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert ((genA * genB) ^ 3) _)))
  have htrans : u ^ s₁ * v ^ s₂ = 1 :=
    presentedGroup_of_two_rels
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_singleton _))))
  have ha_sq : a ^ 2 = a⁻¹ := by
    rw [eq_inv_iff_mul_eq_one]; simpa [pow_succ, mul_assoc] using ha3
  have hb_sq : b ^ 2 = b⁻¹ := by
    rw [eq_inv_iff_mul_eq_one]; simpa [pow_succ, mul_assoc] using hb3
  have hcomm : Commute u v := by
    change u * v = v * u
    have hab3_inv : b⁻¹ * a⁻¹ * b⁻¹ * a⁻¹ * b⁻¹ = a := by
      have h1 : (a * b) * (a * b) * (a * b) = 1 := by simpa [pow_three, mul_assoc] using hab3
      have h2 : ((a * b) * (a * b) * (a * b))⁻¹ = 1 := by rw [h1, inv_one]
      have h3 : (b⁻¹ * a⁻¹ * b⁻¹ * a⁻¹ * b⁻¹) * a⁻¹ = 1 := by
        simpa [mul_inv_rev, mul_assoc] using h2
      exact eq_of_mul_inv_eq_one h3
    have hquot : (u * v) * (v * u)⁻¹ = 1 := by
      calc (a * b⁻¹ * (a⁻¹ * b)) * (a⁻¹ * b * (a * b⁻¹))⁻¹
          = a * b⁻¹ * a⁻¹ * (b * b) * a⁻¹ * b⁻¹ * a := by
              simp [mul_inv_rev, mul_assoc]
        _ = a * (b⁻¹ * a⁻¹ * b⁻¹ * a⁻¹ * b⁻¹) * a := by
              rw [← sq, hb_sq]; simp [mul_assoc]
        _ = a * a * a := by rw [hab3_inv]
        _ = a ^ 3 := by simp [pow_three, mul_assoc]
        _ = 1 := ha3
    exact eq_of_mul_inv_eq_one hquot
  have hb_inv_u : b⁻¹ * u * b = v⁻¹ := by
    change b⁻¹ * (a * b⁻¹) * b = (a⁻¹ * b)⁻¹
    simp [mul_inv_rev, mul_assoc]
  have hb_inv_v : b⁻¹ * v * b = u * v⁻¹ := by
    have h1 : b⁻¹ * v * b = b⁻¹ * a⁻¹ * b⁻¹ := by
      calc b⁻¹ * (a⁻¹ * b) * b = b⁻¹ * a⁻¹ * (b * b) := by simp [mul_assoc]
        _ = b⁻¹ * a⁻¹ * b⁻¹ := by rw [← sq, hb_sq]
    have h2 : v⁻¹ * u = b⁻¹ * a⁻¹ * b⁻¹ := by
      calc (a⁻¹ * b)⁻¹ * (a * b⁻¹) = b⁻¹ * (a * a) * b⁻¹ := by
            simp [mul_inv_rev, mul_assoc]
        _ = b⁻¹ * a⁻¹ * b⁻¹ := by rw [← sq, ha_sq]
    rw [h1, ← h2, (hcomm.inv_right).eq]
  have hbv : b * v * b⁻¹ = u⁻¹ := by
    have h1 : b * v⁻¹ * b⁻¹ = u := by
      calc b * v⁻¹ * b⁻¹ = b * (b⁻¹ * u * b) * b⁻¹ := by rw [hb_inv_u]
        _ = u := by simp [mul_assoc]
    calc b * v * b⁻¹ = (b * v⁻¹ * b⁻¹)⁻¹ := by simp [mul_inv_rev, mul_assoc]
      _ = u⁻¹ := by rw [h1]
  have hbu : b * u * b⁻¹ = u⁻¹ * v := by
    have h1 : b * (u * v⁻¹) * b⁻¹ = v := by
      calc b * (u * v⁻¹) * b⁻¹ = b * (b⁻¹ * v * b) * b⁻¹ := by rw [hb_inv_v]
        _ = v := by simp [mul_assoc]
    have h2 : (b * u * b⁻¹) * u = v := by
      have h3 : (b * u * b⁻¹) * (b * v * b⁻¹)⁻¹ = v := by simpa [mul_assoc] using h1
      rwa [hbv, inv_inv] at h3
    exact (eq_mul_inv_of_mul_eq h2).trans hcomm.inv_left.symm.eq
  have hlat2 : u ^ (-(s₂ : ℤ)) * v ^ ((s₁ : ℤ) + (s₂ : ℤ)) = 1 := by
    let c := MulAut.conj b⁻¹
    have hc1 := congrArg c htrans
    simp only [map_one, map_mul, map_pow, c, MulAut.conj_apply, inv_inv, hb_inv_u,
      hb_inv_v] at hc1
    have hc1' : u ^ (s₂ : ℤ) * v ^ (-((s₁ : ℤ) + (s₂ : ℤ))) = 1 := by
      have hl := zpow_lattice_combination hcomm 0 (-1) 1 (-1) (s₁ : ℤ) (s₂ : ℤ)
      have he1 : (s₁ : ℤ) * 0 + (s₂ : ℤ) * 1 = (s₂ : ℤ) := by ring
      have he2 : (s₁ : ℤ) * (-1) + (s₂ : ℤ) * (-1) = -((s₁ : ℤ) + (s₂ : ℤ)) := by ring
      rw [he1, he2] at hl
      rw [hl]
      simpa only [zpow_zero, one_mul, zpow_neg, zpow_one, zpow_natCast] using hc1
    have hc2 := congrArg Inv.inv hc1'
    simp only [inv_one, mul_inv_rev, ← zpow_neg, neg_neg] at hc2
    exact (hcomm.zpow_zpow _ _).eq.trans hc2
  refine ⟨hb3, hcomm, ?_, hbu, hbv⟩
  intro w hw
  rcases mem_hexLattice_iff.mp hw with ⟨x, y, rfl⟩
  have hcomb :=
    zpow_lattice_combination hcomm (s₁ : ℤ) (s₂ : ℤ) (-(s₂ : ℤ)) ((s₁ : ℤ) + (s₂ : ℤ)) x y
  rw [zpow_natCast, zpow_natCast, htrans, hlat2, one_zpow, one_zpow, one_mul] at hcomb
  change u ^ (x * (s₁ : ℤ) - y * (s₂ : ℤ)) * v ^ (x * (s₂ : ℤ) + y * ((s₁ : ℤ) + (s₂ : ℤ))) = 1
  rwa [sub_eq_add_neg, ← mul_neg]

private def ofModel333 (s₁ s₂ : ℕ) : Model333 s₁ s₂ →* PresentedGroup (relators333 s₁ s₂) :=
  let a : PresentedGroup (relators333 s₁ s₂) := PresentedGroup.of 0
  let b : PresentedGroup (relators333 s₁ s₂) := PresentedGroup.of 1
  let u : PresentedGroup (relators333 s₁ s₂) := a * b⁻¹
  let v : PresentedGroup (relators333 s₁ s₂) := a⁻¹ * b
  have h := relations333_in_presentedGroup s₁ s₂
  SemidirectProduct.lift
    (quotPairHom (hexLattice s₁ s₂) u v h.2.1 h.2.2.1)
    (zmodPowHom 3 b h.1)
    (semidirect_conj_compat 3 (hexLattice s₁ s₂) (hexRot3 s₁ s₂) (hexPhi3_ofAdd s₁ s₂)
      u v b h.2.1 h.2.2.1 h.1
      (by
        change quotPairHom (hexLattice s₁ s₂) u v h.2.1 h.2.2.1
          (Multiplicative.ofAdd (QuotientAddGroup.mk (-1, 1))) = b * u * b⁻¹
        rw [quotPairHom_ofAdd_mk, zpow_neg, zpow_one, zpow_one]
        exact h.2.2.2.1.symm)
      (by
        change quotPairHom (hexLattice s₁ s₂) u v h.2.1 h.2.2.1
          (Multiplicative.ofAdd (QuotientAddGroup.mk (-1, 0))) = b * v * b⁻¹
        rw [quotPairHom_ofAdd_mk, zpow_neg, zpow_one, zpow_zero, mul_one]
        exact h.2.2.2.2.symm))

/-- Explicit multiplicative isomorphism between the two-generator presentation of the rotational
group of `(3,3,3)_{(s₁,s₂)}` and the semidirect product model `Model333 s₁ s₂`. -/
def presentedGroup333EquivModel333 (s₁ s₂ : ℕ) :
    PresentedGroup (relators333 s₁ s₂) ≃* Model333 s₁ s₂ :=
  let toM : PresentedGroup (relators333 s₁ s₂) →* Model333 s₁ s₂ :=
    PresentedGroup.toGroup (f := finTwoPair (model333A s₁ s₂) (model333B s₁ s₂)) fun r hr ↦ by
      rcases hr with rfl | rfl | rfl | hr4
      · simp [finTwoPair, genA, model333A_pow_three]
      · simp [finTwoPair, genB, model333B_pow_three]
      · simp [finTwoPair, genA, genB, model333A_mul_model333B_pow_three]
      · rw [Set.mem_singleton_iff] at hr4; subst hr4
        simp [finTwoPair, genA, genB, model333A_mul_model333B_inv, model333A_inv_mul_model333B,
          model333U_pow_mul_model333V_pow]
  have hU333 : model333U s₁ s₂ =
      SemidirectProduct.inl (Multiplicative.ofAdd (QuotientAddGroup.mk (1, 0))) := rfl
  have hV333 : model333V s₁ s₂ =
      SemidirectProduct.inl (Multiplicative.ofAdd (QuotientAddGroup.mk (0, 1))) := rfl
  have hB333 : model333B s₁ s₂ = SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 3)) := rfl
  have hA333 : model333A s₁ s₂ = model333U s₁ s₂ * model333B s₁ s₂ := rfl
  MonoidHom.toMulEquiv toM (ofModel333 s₁ s₂)
    (PresentedGroup.ext fun i ↦ by
      have hv1 : (1 : ZMod 3).val = 1 := rfl
      fin_cases i
      · change ofModel333 s₁ s₂ (model333A s₁ s₂) = PresentedGroup.of 0
        rw [hA333, hU333, hB333]
        simp [ofModel333, quotPairHom_ofAdd_mk, zmodPowHom_ofAdd, hv1]
      · change ofModel333 s₁ s₂ (model333B s₁ s₂) = PresentedGroup.of 1
        rw [hB333]
        simp [ofModel333, zmodPowHom_ofAdd, hv1])
    (semidirect_end_eq_id _
      (by
        change toM (ofModel333 s₁ s₂ (model333U s₁ s₂)) = model333U s₁ s₂
        rw [hU333]
        simpa [ofModel333, quotPairHom_ofAdd_mk, toM, finTwoPair, model333A_mul_model333B_inv]
          using hU333)
      (by
        change toM (ofModel333 s₁ s₂ (model333V s₁ s₂)) = model333V s₁ s₂
        rw [hV333]
        simpa [ofModel333, quotPairHom_ofAdd_mk, toM, finTwoPair, model333A_inv_mul_model333B]
          using hV333)
      (by
        have hv1 : (1 : ZMod 3).val = 1 := rfl
        change toM (ofModel333 s₁ s₂ (model333B s₁ s₂)) = model333B s₁ s₂
        rw [hB333]
        simpa [ofModel333, zmodPowHom_ofAdd, toM, finTwoPair, hv1] using hB333))

@[simp] theorem presentedGroup333EquivModel333_of_zero (s₁ s₂ : ℕ) :
    presentedGroup333EquivModel333 s₁ s₂ (PresentedGroup.of 0) = model333A s₁ s₂ := by
  rw [presentedGroup333EquivModel333, MonoidHom.toMulEquiv_apply, PresentedGroup.toGroup.of]
  rfl

@[simp] theorem presentedGroup333EquivModel333_of_one (s₁ s₂ : ℕ) :
    presentedGroup333EquivModel333 s₁ s₂ (PresentedGroup.of 1) = model333B s₁ s₂ := by
  rw [presentedGroup333EquivModel333, MonoidHom.toMulEquiv_apply, PresentedGroup.toGroup.of]
  rfl

/-- The faithful transitive permutation degrees of `PresentedGroup (relators333 s₁ s₂)` coincide
with those of `Model333 s₁ s₂`. -/
theorem faithfulTransitiveDegrees_presentedGroup333 (s₁ s₂ : ℕ) :
    faithfulTransitiveDegrees (PresentedGroup (relators333 s₁ s₂)) =
      faithfulTransitiveDegrees (Model333 s₁ s₂) :=
  faithfulTransitiveDegrees_eq_of_mulEquiv (presentedGroup333EquivModel333 s₁ s₂)

end Papers.arxiv_2308_16841
