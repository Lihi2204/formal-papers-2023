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

public import Papers.arxiv_2303_04886.Defs
public import Mathlib.GroupTheory.SemidirectProduct

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity

/-!
# Explicit $p$-Group Average-Order Ratio Family (`arXiv:2303.04886`)

Constructs, for every prime $p$, an explicit family of finite $p$-groups
$G_p = N_p \rtimes C_p$ where $N_p$ is the multiplicative group of zero-sum functions
$\mathbb{Z}/p\mathbb{Z} \to \mathbb{Z}/p^3\mathbb{Z}$ and $C_p$ acts by cyclic coordinate shifts,
together with the lower bound $o(N_p) \ge p^3 / 2$, the upper bound
$o(G_p) \le o(N_p) / p + (p - 1)$, and the resulting ratio bound
$o(G_p) / o(N_p) \le 1 / p + 2 / p^2 \to 0$ used in the proof of Claim 2.7 under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2303_04886.ZeroSumCube`, `Papers.arxiv_2303_04886.zeroSumCubeEquivFin`,
  `Papers.arxiv_2303_04886.natCard_zeroSumCube`: the zero-sum additive subgroup
  $N_p \le (\mathbb{Z}/p\mathbb{Z} \to \mathbb{Z}/p^3\mathbb{Z})$ and its isomorphism with
  $(\mathbb{Z}/p^3\mathbb{Z})^{p - 1}$.
* `Papers.arxiv_2303_04886.NormalAbelianPGroup`,
  `Papers.arxiv_2303_04886.half_cube_le_averageOrder_normalAbelianPGroup`: the normal abelian
  $p$-group $N_p$ and the lower bound $p^3 / 2 \le o(N_p)$.
* `Papers.arxiv_2303_04886.shiftMulAut`, `Papers.arxiv_2303_04886.SemidirectPGroup`,
  `Papers.arxiv_2303_04886.natCard_semidirectPGroup`,
  `Papers.arxiv_2303_04886.isPGroup_semidirectPGroup`,
  `Papers.arxiv_2303_04886.orderOf_semidirectPGroup_of_right_ne_one`: the semidirect product
  $G_p = N_p \rtimes C_p$, its $p$-group property, and element orders outside $N_p$.
* `Papers.arxiv_2303_04886.averageOrder_semidirectPGroup_le`,
  `Papers.arxiv_2303_04886.semidirectPGroup_ratio_le`,
  `Papers.arxiv_2303_04886.semidirectPGroup_ratio_mem_nilpotent`,
  `Papers.arxiv_2303_04886.tendsto_semidirectPGroup_ratio_zero`,
  `Papers.arxiv_2303_04886.semidirectPGroup_ratio_lt_one_of_three_le`: average-order ratio
  bounds, membership in $O_{\mathcal{N}}$, limit $0$, and strict bound $< 1$ for $p \ge 3$.

## Source correspondence

* Section 1 and Section 2, Claim 2.7 (`main.tex:75,183-195`):
  explicit $p$-group family $G_p = N_p \rtimes C_p$ realizing small ratios $o(G_p) / o(N_p) \to 0$
  in $O_{\mathcal{N}}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_04886

open Filter Topology

universe u

/-! ### Zero-Sum Subgroup and Normal Abelian $p$-Group $N_p$ -/

section ZeroSumAndNormalGroup

/-- Additive subgroup of functions `ZMod p → ZMod (p ^ 3)` whose coordinates sum to `0`
(defined as `⊥` when `p = 0`). -/
def ZeroSumCube (p : ℕ) : AddSubgroup (ZMod p → ZMod (p ^ 3)) :=
  if h : p = 0 then ⊥
  else
    let _ : NeZero p := ⟨h⟩
    { carrier := { a | ∑ i : ZMod p, a i = 0 }
      zero_mem' := by simp
      add_mem' := fun ha hb ↦ by
        simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib]
        rw [ha, hb, add_zero]
      neg_mem' := fun ha ↦ by
        simp only [Set.mem_ofPred_eq, Pi.neg_apply, Finset.sum_neg_distrib]
        rw [ha, neg_zero] }

/-- For `p = 0`, `ZeroSumCube 0` is `⊥`. -/
@[simp]
theorem zeroSumCube_zero : ZeroSumCube 0 = ⊥ := by
  simp [ZeroSumCube]

/-- Membership characterization for `ZeroSumCube p` when `[NeZero p]`. -/
@[simp]
theorem mem_zeroSumCube_iff {p : ℕ} [NeZero p] (a : ZMod p → ZMod (p ^ 3)) :
    a ∈ ZeroSumCube p ↔ ∑ i : ZMod p, a i = 0 := by
  simp [ZeroSumCube, NeZero.ne p]

/-- Definitional formula for the carrier of `ZeroSumCube p` when `[NeZero p]`. -/
theorem zeroSumCube_def (p : ℕ) [NeZero p] :
    (ZeroSumCube p : Set (ZMod p → ZMod (p ^ 3))) = { a | ∑ i : ZMod p, a i = 0 } := by
  ext a
  exact mem_zeroSumCube_iff a

private def finEquivZMod (p : ℕ) [NeZero p] : Fin p ≃ ZMod p where
  toFun k := (k.1 : ZMod p)
  invFun i := ⟨i.val, ZMod.val_lt i⟩
  left_inv k := Fin.ext (ZMod.val_natCast_of_lt k.isLt)
  right_inv i := ZMod.natCast_zmod_val i

/-- Additive isomorphism between `ZeroSumCube p` and `Fin (p - 1) → ZMod (p ^ 3)` for a prime
$p$, given by restriction to the first $p - 1$ coordinates. -/
def zeroSumCubeEquivFin (p : ℕ) (hp : p.Prime) :
    ZeroSumCube p ≃+ (Fin (p - 1) → ZMod (p ^ 3)) where
  toFun a k := a.1 (k.1 : ZMod p)
  invFun v :=
    ⟨fun i : ZMod p ↦
      if h : i.val < p - 1 then v ⟨i.val, h⟩ else -∑ k : Fin (p - 1), v k,
     by
      let _ : NeZero p := ⟨hp.ne_zero⟩
      rw [mem_zeroSumCube_iff]
      have hsum := Fintype.sum_equiv (finEquivZMod p)
        (fun j : Fin p ↦
          if h : ((j.1 : ZMod p)).val < p - 1 then v ⟨((j.1 : ZMod p)).val, h⟩
          else -∑ k : Fin (p - 1), v k)
        (fun i : ZMod p ↦
          if h : i.val < p - 1 then v ⟨i.val, h⟩ else -∑ k : Fin (p - 1), v k)
        (fun _ ↦ rfl)
      rw [← hsum]
      let e : Fin ((p - 1) + 1) ≃ Fin p := finCongr (by have := hp.one_lt; omega)
      rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fin.sum_univ_castSucc]
      have hcast : ∀ k : Fin (p - 1),
          (if h : (((e k.castSucc).1 : ZMod p)).val < p - 1
           then v ⟨(((e k.castSucc).1 : ZMod p)).val, h⟩
           else -∑ j : Fin (p - 1), v j) = v k := fun k ↦ by
        have hlt : (e k.castSucc).1 < p := (e k.castSucc).isLt
        have hval : (((e k.castSucc).1 : ZMod p)).val = k.1 := by
          rw [ZMod.val_natCast_of_lt hlt]
          simp [e]
        split_ifs with hlt'
        · congr 1
          exact Fin.ext hval
        · omega
      have hlast :
          (if h : (((e (Fin.last (p - 1))).1 : ZMod p)).val < p - 1
           then v ⟨(((e (Fin.last (p - 1))).1 : ZMod p)).val, h⟩
           else -∑ j : Fin (p - 1), v j) = -∑ j : Fin (p - 1), v j := by
        have hlt : (e (Fin.last (p - 1))).1 < p := (e (Fin.last (p - 1))).isLt
        have hval : (((e (Fin.last (p - 1))).1 : ZMod p)).val = p - 1 := by
          rw [ZMod.val_natCast_of_lt hlt]
          simp [e]
        split_ifs with hlt'
        · omega
        · rfl
      rw [Finset.sum_congr rfl fun k _ ↦ hcast k, hlast, add_neg_cancel]⟩
  left_inv a := by
    let _ : NeZero p := ⟨hp.ne_zero⟩
    ext i
    dsimp only
    split_ifs with h
    · simp only [ZMod.natCast_zmod_val]
    · have hval : i.val = p - 1 := by
        have hi := ZMod.val_lt i
        omega
      have hi_eq : i = ((p - 1 : ℕ) : ZMod p) := by
        rw [← hval, ZMod.natCast_zmod_val]
      have ha : ∑ j : ZMod p, a.1 j = 0 := (mem_zeroSumCube_iff a.1).mp a.2
      have hsum := Fintype.sum_equiv (finEquivZMod p)
        (fun j : Fin p ↦ a.1 (j.1 : ZMod p)) a.1 (fun _ ↦ rfl)
      let e : Fin ((p - 1) + 1) ≃ Fin p := finCongr (by have := hp.one_lt; omega)
      have hsum2 := Fintype.sum_equiv e
        (fun j : Fin ((p - 1) + 1) ↦ a.1 ((e j).1 : ZMod p))
        (fun j : Fin p ↦ a.1 (j.1 : ZMod p)) (fun _ ↦ rfl)
      rw [← hsum, ← hsum2, Fin.sum_univ_castSucc] at ha
      have hcast : ∑ k : Fin (p - 1), a.1 ((e k.castSucc).1 : ZMod p) =
          ∑ k : Fin (p - 1), a.1 (k.1 : ZMod p) :=
        Finset.sum_congr rfl fun k _ ↦ by simp [e]
      have hlast : a.1 ((e (Fin.last (p - 1))).1 : ZMod p) = a.1 i := by
        rw [hi_eq]
        simp [e]
      rw [hcast, hlast] at ha
      exact (eq_neg_of_add_eq_zero_right ha).symm
  right_inv v := by
    let _ : NeZero p := ⟨hp.ne_zero⟩
    ext k
    dsimp only
    have hk_lt : k.1 < p := by
      have := k.isLt
      omega
    have hk : (k.1 : ZMod p).val < p - 1 := by
      rw [ZMod.val_natCast_of_lt hk_lt]
      exact k.isLt
    split_ifs
    · congr 1
      exact Fin.ext (ZMod.val_natCast_of_lt hk_lt)
  map_add' _ _ := rfl

/-- Evaluation of `zeroSumCubeEquivFin` at coordinate `k : Fin (p - 1)`. -/
@[simp]
theorem zeroSumCubeEquivFin_apply (p : ℕ) (hp : p.Prime) (a : ZeroSumCube p)
    (k : Fin (p - 1)) :
    zeroSumCubeEquivFin p hp a k = a.1 (k.1 : ZMod p) := by rfl

/-- Coordinate evaluation of `(zeroSumCubeEquivFin p hp).symm v`. -/
@[simp]
theorem zeroSumCubeEquivFin_symm_apply_coe (p : ℕ) (hp : p.Prime)
    (v : Fin (p - 1) → ZMod (p ^ 3)) (i : ZMod p) :
    ((zeroSumCubeEquivFin p hp).symm v).1 i =
      if h : i.val < p - 1 then v ⟨i.val, h⟩ else -∑ k : Fin (p - 1), v k := by rfl

/-- Cardinality of `ZeroSumCube p` for a prime $p$: $|N_p| = (p^3)^{p - 1}$. -/
theorem natCard_zeroSumCube {p : ℕ} (hp : p.Prime) :
    Nat.card (ZeroSumCube p) = (p ^ 3) ^ (p - 1) := by
  have : NeZero (p ^ 3) := ⟨pow_ne_zero 3 hp.ne_zero⟩
  rw [Nat.card_congr (zeroSumCubeEquivFin p hp).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_fun, ZMod.card (p ^ 3), Fintype.card_fin]

/-- Normal abelian $p$-group $N_p$, realized as `Multiplicative (ZeroSumCube p)`. -/
abbrev NormalAbelianPGroup (p : ℕ) : Type :=
  Multiplicative (ZeroSumCube p)

private lemma nsmul_pow_three_eq_zero_of_zeroSumCube {p : ℕ} (a : ZeroSumCube p) :
    p ^ 3 • a = 0 := by
  ext i
  change p ^ 3 • a.1 i = 0
  rw [nsmul_eq_mul, Nat.cast_pow, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

private lemma orderOf_normalAbelianPGroup_eq_pow_three {p : ℕ} (hp : p.Prime)
    {a : ZeroSumCube p} (ha : ¬ p ∣ (a.1 0).val) :
    orderOf (Multiplicative.ofAdd a) = p ^ 3 := by
  have : NeZero (p ^ 3) := ⟨pow_ne_zero 3 hp.ne_zero⟩
  have hdvd : addOrderOf a ∣ p ^ 3 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr (nsmul_pow_three_eq_zero_of_zeroSumCube a)
  have hndvd : ¬ addOrderOf a ∣ p ^ 2 := by
    intro hd
    have hzero : p ^ 2 • a = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp hd
    have h0 : p ^ 2 • a.1 0 = 0 := congrArg (fun x : ZeroSumCube p ↦ x.1 0) hzero
    rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val (a.1 0), ← Nat.cast_mul,
      ZMod.natCast_eq_zero_iff] at h0
    have h0' : p ^ 2 * p ∣ p ^ 2 * (a.1 0).val :=
      dvd_trans (dvd_of_eq (by ring)) h0
    rw [Nat.mul_dvd_mul_iff_left (pow_pos hp.pos 2)] at h0'
    exact ha h0'
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hk3 : k = 3 := by
    by_contra hk_ne
    have hk2 : k ≤ 2 := by omega
    exact hndvd (hk ▸ Nat.pow_dvd_pow p hk2)
  rw [orderOf_ofAdd_eq_addOrderOf, hk, hk3]

private def finPredSplitEquiv {p : ℕ} (hp : p.Prime) :
    (Fin (p - 1) → ZMod (p ^ 3)) ≃
      ZMod (p ^ 3) × ({ k : Fin (p - 1) // k ≠ ⟨0, Nat.sub_pos_of_lt hp.one_lt⟩ } →
        ZMod (p ^ 3)) where
  toFun v := (v ⟨0, Nat.sub_pos_of_lt hp.one_lt⟩, fun k ↦ v k.1)
  invFun q k :=
    if h : k = ⟨0, Nat.sub_pos_of_lt hp.one_lt⟩ then q.1 else q.2 ⟨k, h⟩
  left_inv v := funext fun k ↦ by
    by_cases h : k = ⟨0, Nat.sub_pos_of_lt hp.one_lt⟩ <;> simp [h]
  right_inv q := Prod.ext (by simp) (funext fun k ↦ by simp [k.2])

private lemma card_filter_not_dvd_zmod_cube {p : ℕ} (hp : p.Prime) [NeZero (p ^ 3)] :
    (Finset.univ.filter (fun x : ZMod (p ^ 3) ↦ ¬ p ∣ x.val)).card = p ^ 3 - p ^ 2 := by
  let S := Finset.univ.filter (fun x : ZMod (p ^ 3) ↦ ¬ p ∣ x.val)
  let T := Finset.univ.filter (fun x : ZMod (p ^ 3) ↦ p ∣ x.val)
  have hsum : T.card + S.card = Fintype.card (ZMod (p ^ 3)) :=
    Finset.card_filter_add_card_filter_not (fun x : ZMod (p ^ 3) ↦ p ∣ x.val)
  let f : Fin (p ^ 2) → ZMod (p ^ 3) := fun y ↦ ((p * y.1 : ℕ) : ZMod (p ^ 3))
  have hf_val : ∀ y : Fin (p ^ 2), (f y).val = p * y.1 := fun y ↦ by
    apply ZMod.val_natCast_of_lt
    calc
      p * y.1 < p * p ^ 2 := Nat.mul_lt_mul_of_pos_left y.isLt hp.pos
      _ = p ^ 3 := by ring
  have hf_inj : Function.Injective f := fun y₁ y₂ h ↦ by
    have hv := congrArg ZMod.val h
    rw [hf_val y₁, hf_val y₂] at hv
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hp.pos hv)
  have himg : Finset.univ.image f = T := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, T]
    constructor
    · rintro ⟨y, rfl⟩
      rw [hf_val y]
      exact dvd_mul_right p y.1
    · intro hx
      have hx_lt : x.val / p < p ^ 2 := by
        rw [Nat.div_lt_iff_lt_mul hp.pos]
        calc
          x.val < p ^ 3 := ZMod.val_lt x
          _ = p ^ 2 * p := by ring
      refine ⟨⟨x.val / p, hx_lt⟩, ?_⟩
      change ((p * (x.val / p) : ℕ) : ZMod (p ^ 3)) = x
      rw [Nat.mul_div_cancel' hx, ZMod.natCast_zmod_val]
  have hT : T.card = p ^ 2 := by
    rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  rw [ZMod.card (p ^ 3), hT] at hsum
  dsimp only [S] at hsum
  omega

/-- Lower bound $p^3 / 2 \le o(N_p)$ for every prime $p$. -/
theorem half_cube_le_averageOrder_normalAbelianPGroup {p : ℕ} (hp : p.Prime) :
    (p : ℝ) ^ 3 / 2 ≤ (Monoid.averageOrder (NormalAbelianPGroup p) : ℝ) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 3) := ⟨pow_ne_zero 3 hp.ne_zero⟩
  let R := { k : Fin (p - 1) // k ≠ ⟨0, Nat.sub_pos_of_lt hp.one_lt⟩ } → ZMod (p ^ 3)
  let e : NormalAbelianPGroup p ≃ ZMod (p ^ 3) × R :=
    Multiplicative.toAdd.trans ((zeroSumCubeEquivFin p hp).toEquiv.trans (finPredSplitEquiv hp))
  have he_zero : ∀ q : ZMod (p ^ 3) × R, (e.symm q).toAdd.1 0 = q.1 := fun q ↦ by
    have h0 : ((⟨0, Nat.sub_pos_of_lt hp.one_lt⟩ : Fin (p - 1)).1 : ZMod p) = 0 := by simp
    rw [← h0, ← zeroSumCubeEquivFin_apply p hp]
    change (zeroSumCubeEquivFin p hp)
      ((zeroSumCubeEquivFin p hp).symm ((finPredSplitEquiv hp).symm q))
      ⟨0, Nat.sub_pos_of_lt hp.one_lt⟩ = q.1
    rw [(zeroSumCubeEquivFin p hp).apply_symm_apply]
    simp [finPredSplitEquiv]
  have : Finite (NormalAbelianPGroup p) := Finite.of_equiv _ e.symm
  let _ := Fintype.ofFinite (NormalAbelianPGroup p)
  let S := Finset.univ.filter (fun x : ZMod (p ^ 3) ↦ ¬ p ∣ x.val)
  let sub : Finset (NormalAbelianPGroup p) :=
    (S ×ˢ (Finset.univ : Finset R)).map e.symm.toEmbedding
  have hord_sub : ∀ u ∈ sub, orderOf u = p ^ 3 := by
    intro u hu
    rw [Finset.mem_map] at hu
    rcases hu with ⟨q, hq, rfl⟩
    rw [Finset.mem_product] at hq
    have hqS : ¬ p ∣ q.1.val := (Finset.mem_filter.mp hq.1).2
    have ha : ¬ p ∣ ((e.symm q).toAdd.1 0).val := by
      rwa [he_zero q]
    have hord := orderOf_normalAbelianPGroup_eq_pow_three hp ha
    simpa [ofAdd_toAdd] using hord
  have hsum_ge : (p ^ 3 - p ^ 2) * Fintype.card R * p ^ 3 ≤
      Monoid.elementOrderSum (NormalAbelianPGroup p) := by
    rw [Monoid.elementOrderSum_eq_sum]
    calc
      (p ^ 3 - p ^ 2) * Fintype.card R * p ^ 3
          = sub.card * p ^ 3 := by
            rw [Finset.card_map, Finset.card_product, Finset.card_univ,
              card_filter_not_dvd_zmod_cube hp]
      _ = ∑ _ ∈ sub, p ^ 3 := by rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ u ∈ sub, orderOf u := Finset.sum_congr rfl fun u hu ↦ (hord_sub u hu).symm
      _ ≤ ∑ u : NormalAbelianPGroup p, orderOf u :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hcard : Nat.card (NormalAbelianPGroup p) = p ^ 3 * Fintype.card R := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card (p ^ 3)]
  have hpow_le : p ^ 3 ≤ 2 * (p ^ 3 - p ^ 2) := by
    have hp2 : 2 ≤ p := hp.two_le
    have h2p : 2 * p ^ 2 ≤ p ^ 3 := by
      calc
        2 * p ^ 2 ≤ p * p ^ 2 := Nat.mul_le_mul_right (p ^ 2) hp2
        _ = p ^ 3 := by ring
    omega
  have hnat_le : p ^ 3 * Nat.card (NormalAbelianPGroup p) ≤
      2 * Monoid.elementOrderSum (NormalAbelianPGroup p) := by
    rw [hcard]
    calc
      p ^ 3 * (p ^ 3 * Fintype.card R)
          ≤ 2 * (p ^ 3 - p ^ 2) * (p ^ 3 * Fintype.card R) :=
            Nat.mul_le_mul_right _ hpow_le
      _ = 2 * ((p ^ 3 - p ^ 2) * Fintype.card R * p ^ 3) := by ring
      _ ≤ 2 * Monoid.elementOrderSum (NormalAbelianPGroup p) :=
            Nat.mul_le_mul_left 2 hsum_ge
  have hcard_pos : (0 : ℝ) < (Nat.card (NormalAbelianPGroup p) : ℝ) :=
    Nat.cast_pos.mpr Nat.card_pos
  have hreal_le : (p : ℝ) ^ 3 * (Nat.card (NormalAbelianPGroup p) : ℝ) ≤
      2 * (Monoid.elementOrderSum (NormalAbelianPGroup p) : ℝ) := by
    exact_mod_cast hnat_le
  rw [Monoid.averageOrder_def]
  push_cast
  rw [div_le_div_iff₀ (by norm_num) hcard_pos]
  linarith

end ZeroSumAndNormalGroup

/-! ### Cyclic Shift Action and Semidirect $p$-Group $G_p = N_p \rtimes C_p$ -/

section SemidirectConstruction

private def shiftAddHom (p : ℕ) (k : ZMod p) : ZeroSumCube p →+ ZeroSumCube p where
  toFun a :=
    ⟨fun i ↦ a.1 (i - k), by
      by_cases hp : p = 0
      · subst hp
        have ha0 : a.1 = 0 := congrArg Subtype.val (by simpa [zeroSumCube_zero] using a.2)
        simp only [zeroSumCube_zero, AddSubgroup.mem_bot]
        ext i
        simp [ha0]
      · have : NeZero p := ⟨hp⟩
        rw [mem_zeroSumCube_iff]
        have hsum := Fintype.sum_equiv (Equiv.subRight k) (fun i ↦ a.1 (i - k)) a.1
          (fun _ ↦ rfl)
        rw [hsum]
        exact (mem_zeroSumCube_iff a.1).mp a.2⟩
  map_zero' := by ext i; rfl
  map_add' _ _ := by ext i; rfl

private def shiftAddEquiv (p : ℕ) (k : ZMod p) : ZeroSumCube p ≃+ ZeroSumCube p where
  toFun := shiftAddHom p k
  invFun := shiftAddHom p (-k)
  left_inv a := by
    ext i
    dsimp [shiftAddHom]
    rw [sub_neg_eq_add, add_sub_cancel_right]
  right_inv a := by
    ext i
    dsimp [shiftAddHom]
    rw [sub_neg_eq_add, sub_add_cancel]
  map_add' _ _ := rfl

/-- Cyclic coordinate-shift action `Multiplicative (ZMod p) →* MulAut (NormalAbelianPGroup p)`
given by `(shiftMulAut p k a).toAdd.1 i = a.toAdd.1 (i - k.toAdd)`. -/
def shiftMulAut (p : ℕ) : Multiplicative (ZMod p) →* MulAut (NormalAbelianPGroup p) where
  toFun k := (shiftAddEquiv p k.toAdd).toMultiplicative
  map_one' := by
    ext a i
    change (shiftAddEquiv p (Multiplicative.toAdd (1 : Multiplicative (ZMod p))) a.toAdd).1 i =
      a.toAdd.1 i
    simp [shiftAddEquiv, shiftAddHom]
  map_mul' k₁ k₂ := by
    ext a i
    change (shiftAddEquiv p (k₁.toAdd + k₂.toAdd) a.toAdd).1 i =
      (shiftAddEquiv p k₁.toAdd (shiftAddEquiv p k₂.toAdd a.toAdd)).1 i
    simp only [shiftAddEquiv, shiftAddHom, AddEquiv.coe_mk, Equiv.coe_fn_mk,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [sub_add_eq_sub_sub]

/-- Coordinate formula for the cyclic shift action `shiftMulAut`. -/
@[simp]
theorem shiftMulAut_apply_coe (p : ℕ) (k : Multiplicative (ZMod p))
    (a : NormalAbelianPGroup p) (i : ZMod p) :
    (shiftMulAut p k a).toAdd.1 i = a.toAdd.1 (i - k.toAdd) := by rfl

/-- The finite $p$-group $G_p = N_p \rtimes C_p$ constructed from `NormalAbelianPGroup p` and
`Multiplicative (ZMod p)` via `shiftMulAut p`. -/
abbrev SemidirectPGroup (p : ℕ) : Type :=
  SemidirectProduct (NormalAbelianPGroup p) (Multiplicative (ZMod p)) (shiftMulAut p)

private def semidirectPGroupEquivProd (p : ℕ) :
    SemidirectPGroup p ≃ NormalAbelianPGroup p × Multiplicative (ZMod p) where
  toFun x := (x.left, x.right)
  invFun q := SemidirectProduct.mk q.1 q.2
  left_inv _ := rfl
  right_inv _ := rfl

/-- Cardinality of `SemidirectPGroup p` for a prime $p$: $|G_p| = p^{3 (p - 1) + 1}$. -/
theorem natCard_semidirectPGroup {p : ℕ} (hp : p.Prime) :
    Nat.card (SemidirectPGroup p) = p ^ (3 * (p - 1) + 1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcard_ZMod : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card p]
  rw [Nat.card_congr (semidirectPGroupEquivProd p), Nat.card_prod,
    show Nat.card (NormalAbelianPGroup p) = Nat.card (ZeroSumCube p) from rfl,
    natCard_zeroSumCube hp, hcard_ZMod, ← pow_mul, pow_succ]

/-- For every prime $p$, `SemidirectPGroup p` is a finite $p$-group. -/
theorem isPGroup_semidirectPGroup {p : ℕ} (hp : p.Prime) :
    IsPGroup p (SemidirectPGroup p) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 3) := ⟨pow_ne_zero 3 hp.ne_zero⟩
  have : Finite (SemidirectPGroup p) :=
    Finite.of_equiv _ (semidirectPGroupEquivProd p).symm
  exact IsPGroup.iff_card.mpr ⟨3 * (p - 1) + 1, natCard_semidirectPGroup hp⟩

private lemma semidirectPGroup_pow (p : ℕ) (u : NormalAbelianPGroup p)
    (k : Multiplicative (ZMod p)) (n : ℕ) :
    (SemidirectProduct.mk u k : SemidirectPGroup p) ^ n =
      SemidirectProduct.mk (∏ j ∈ Finset.range n, shiftMulAut p (k ^ j) u) (k ^ n) := by
  induction n with
  | zero =>
    ext <;> simp
  | succ n ih =>
    rw [pow_succ _ n, ih]
    ext
    · rw [SemidirectProduct.mul_left, Finset.prod_range_succ]
    · rw [SemidirectProduct.mul_right, pow_succ k n]

/-- Every element of `SemidirectPGroup p` outside the normal subgroup $N_p$ has order exactly $p$
for prime $p$. -/
theorem orderOf_semidirectPGroup_of_right_ne_one {p : ℕ} (hp : p.Prime)
    {u : NormalAbelianPGroup p} {k : Multiplicative (ZMod p)} (hk : k ≠ 1) :
    orderOf (SemidirectProduct.mk u k : SemidirectPGroup p) = p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hkp : k ^ p = 1 := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hprod : ∏ j ∈ Finset.range p, shiftMulAut p (k ^ j) u = 1 := by
    apply Multiplicative.toAdd.injective
    ext i
    rw [toAdd_prod, toAdd_one]
    change (ZeroSumCube p).subtype
      (∑ j ∈ Finset.range p, (shiftMulAut p (k ^ j) u).toAdd) i = 0
    rw [map_sum, Finset.sum_apply]
    change ∑ j ∈ Finset.range p, u.toAdd.1 (i - (k ^ j).toAdd) = 0
    have hterm : ∀ j : ℕ, u.toAdd.1 (i - (k ^ j).toAdd) =
        u.toAdd.1 (i - (j : ZMod p) * k.toAdd) := fun j ↦ by
      rw [toAdd_pow, nsmul_eq_mul]
    simp_rw [hterm]
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ u.toAdd.1 (i - (j : ZMod p) * k.toAdd))]
    have hsum1 := Fintype.sum_equiv (finEquivZMod p)
      (fun j : Fin p ↦ u.toAdd.1 (i - ((j.1 : ℕ) : ZMod p) * k.toAdd))
      (fun j : ZMod p ↦ u.toAdd.1 (i - j * k.toAdd))
      (fun _ ↦ rfl)
    rw [hsum1]
    have hk_add : k.toAdd ≠ 0 := fun h0 ↦
      hk (Multiplicative.toAdd.injective (by simpa using h0))
    have hf_inj : Function.Injective (fun j : ZMod p ↦ i - j * k.toAdd) := by
      intro j₁ j₂ hij
      dsimp only at hij
      have hmul : (j₁ - j₂) * k.toAdd = 0 := by
        calc
          (j₁ - j₂) * k.toAdd = j₁ * k.toAdd - j₂ * k.toAdd := sub_mul j₁ j₂ k.toAdd
          _ = (i - j₂ * k.toAdd) - (i - j₁ * k.toAdd) := by ring
          _ = 0 := by rw [hij, sub_self]
      have hdiv : p ∣ (j₁ - j₂).val * k.toAdd.val := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val,
          ZMod.natCast_zmod_val, hmul]
      rcases hp.dvd_mul.mp hdiv with h1 | h2
      · have hsub0 : j₁ - j₂ = 0 := by
          rw [← ZMod.natCast_zmod_val (j₁ - j₂), ZMod.natCast_eq_zero_iff]
          exact h1
        exact sub_eq_zero.mp hsub0
      · exfalso
        have hk_lt : k.toAdd.val < p := ZMod.val_lt k.toAdd
        have hk_pos : 0 < k.toAdd.val := Nat.pos_of_ne_zero fun hz ↦
          hk_add (by rw [← ZMod.natCast_zmod_val k.toAdd, hz, Nat.cast_zero])
        exact Nat.not_dvd_of_pos_of_lt hk_pos hk_lt h2
    let e : ZMod p ≃ ZMod p :=
      Equiv.ofBijective (fun j : ZMod p ↦ i - j * k.toAdd)
        (Finite.injective_iff_bijective.mp hf_inj)
    have hsum2 := Fintype.sum_equiv e
      (fun j : ZMod p ↦ u.toAdd.1 (i - j * k.toAdd))
      u.toAdd.1
      (fun _ ↦ rfl)
    rw [hsum2]
    exact (mem_zeroSumCube_iff u.toAdd.1).mp u.toAdd.2
  have hpow_one : (SemidirectProduct.mk u k : SemidirectPGroup p) ^ p = 1 := by
    rw [semidirectPGroup_pow, hprod, hkp]
    rfl
  have hdvd : orderOf (SemidirectProduct.mk u k : SemidirectPGroup p) ∣ p :=
    orderOf_dvd_of_pow_eq_one hpow_one
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | h_eq
  · exfalso
    have hmk1 : (SemidirectProduct.mk u k : SemidirectPGroup p) = 1 :=
      orderOf_eq_one_iff.mp h1
    exact hk (congrArg SemidirectProduct.right hmk1)
  · exact h_eq

private lemma elementOrderSum_semidirectPGroup_eq {p : ℕ} (hp : p.Prime) :
    Monoid.elementOrderSum (SemidirectPGroup p) =
      Monoid.elementOrderSum (NormalAbelianPGroup p) +
        (p - 1) * (Nat.card (NormalAbelianPGroup p) * p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 3) := ⟨pow_ne_zero 3 hp.ne_zero⟩
  have : Finite (NormalAbelianPGroup p) :=
    Finite.of_equiv _ (zeroSumCubeEquivFin p hp).toEquiv.symm
  have : Finite (SemidirectPGroup p) :=
    Finite.of_equiv _ (semidirectPGroupEquivProd p).symm
  let _ := Fintype.ofFinite (NormalAbelianPGroup p)
  let _ := Fintype.ofFinite (SemidirectPGroup p)
  rw [Monoid.elementOrderSum_eq_sum]
  have hsum_prod := Fintype.sum_equiv (semidirectPGroupEquivProd p)
    (fun x : SemidirectPGroup p ↦ orderOf x)
    (fun q : NormalAbelianPGroup p × Multiplicative (ZMod p) ↦
      orderOf (SemidirectProduct.mk q.1 q.2 : SemidirectPGroup p))
    (fun _ ↦ rfl)
  rw [hsum_prod, Fintype.sum_prod_type_right,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Multiplicative (ZMod p)))]
  have h1 :
      ∑ u : NormalAbelianPGroup p, orderOf (SemidirectProduct.mk u 1 : SemidirectPGroup p) =
        Monoid.elementOrderSum (NormalAbelianPGroup p) := by
    rw [Monoid.elementOrderSum_eq_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    change orderOf (SemidirectProduct.inl (φ := shiftMulAut p) u) = orderOf u
    exact orderOf_injective (SemidirectProduct.inl (φ := shiftMulAut p))
      SemidirectProduct.inl_injective u
  have hrest : ∀ k ∈ Finset.univ.erase (1 : Multiplicative (ZMod p)),
      ∑ u : NormalAbelianPGroup p, orderOf (SemidirectProduct.mk u k : SemidirectPGroup p) =
        Nat.card (NormalAbelianPGroup p) * p := fun k hk ↦ by
    have hk_ne : k ≠ 1 := (Finset.mem_erase.mp hk).1
    have hconst : ∑ _ : NormalAbelianPGroup p, p = Nat.card (NormalAbelianPGroup p) * p := by
      rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]
    rw [← hconst]
    exact Finset.sum_congr rfl fun u _ ↦ orderOf_semidirectPGroup_of_right_ne_one hp hk_ne
  rw [h1, Finset.sum_congr rfl hrest, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_multiplicative, ZMod.card p, smul_eq_mul]

/-- Average-order upper bound $o(G_p) \le o(N_p) / p + (p - 1)$ for prime $p$. -/
theorem averageOrder_semidirectPGroup_le {p : ℕ} (hp : p.Prime) :
    (Monoid.averageOrder (SemidirectPGroup p) : ℝ) ≤
      (Monoid.averageOrder (NormalAbelianPGroup p) : ℝ) / p + (p - 1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 3) := ⟨pow_ne_zero 3 hp.ne_zero⟩
  have : Finite (NormalAbelianPGroup p) :=
    Finite.of_equiv _ (zeroSumCubeEquivFin p hp).toEquiv.symm
  have hcardN_pos : (0 : ℝ) < (Nat.card (NormalAbelianPGroup p) : ℝ) :=
    Nat.cast_pos.mpr Nat.card_pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hcardG : (Nat.card (SemidirectPGroup p) : ℝ) =
      (Nat.card (NormalAbelianPGroup p) : ℝ) * (p : ℝ) := by
    have hnat : Nat.card (SemidirectPGroup p) = Nat.card (NormalAbelianPGroup p) * p := by
      rw [Nat.card_congr (semidirectPGroupEquivProd p), Nat.card_prod,
        Nat.card_eq_fintype_card (α := Multiplicative (ZMod p)),
        Fintype.card_multiplicative, ZMod.card p]
    exact_mod_cast hnat
  have hsum : (Monoid.elementOrderSum (SemidirectPGroup p) : ℝ) =
      (Monoid.elementOrderSum (NormalAbelianPGroup p) : ℝ) +
        ((p : ℝ) - 1) * ((Nat.card (NormalAbelianPGroup p) : ℝ) * (p : ℝ)) := by
    have heq := elementOrderSum_semidirectPGroup_eq hp
    have heqR : (Monoid.elementOrderSum (SemidirectPGroup p) : ℝ) =
        (Monoid.elementOrderSum (NormalAbelianPGroup p) : ℝ) +
          ((p - 1 : ℕ) : ℝ) * ((Nat.card (NormalAbelianPGroup p) : ℝ) * (p : ℝ)) := by
      exact_mod_cast heq
    rw [heqR, Nat.cast_sub hp.one_le, Nat.cast_one]
  rw [Monoid.averageOrder_def, Monoid.averageOrder_def]
  push_cast
  rw [hcardG, hsum, add_div, mul_div_cancel_right₀ _ (mul_ne_zero hcardN_pos.ne' hp_pos.ne'),
    div_div]

/-- Ratio upper bound $o(G_p) / o(N_p) \le 1 / p + 2 / p^2$ for every prime $p$. -/
theorem semidirectPGroup_ratio_le {p : ℕ} (hp : p.Prime) :
    (Monoid.averageOrder (SemidirectPGroup p) : ℝ) /
      (Monoid.averageOrder (NormalAbelianPGroup p) : ℝ) ≤
        1 / (p : ℝ) + 2 / (p : ℝ) ^ 2 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 3) := ⟨pow_ne_zero 3 hp.ne_zero⟩
  have : Finite (NormalAbelianPGroup p) :=
    Finite.of_equiv _ (zeroSumCubeEquivFin p hp).toEquiv.symm
  have hoN_pos : (0 : ℝ) < (Monoid.averageOrder (NormalAbelianPGroup p) : ℝ) :=
    Rat.cast_pos.mpr (Monoid.averageOrder_pos (NormalAbelianPGroup p))
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have havg_le := averageOrder_semidirectPGroup_le hp
  have hhalf := half_cube_le_averageOrder_normalAbelianPGroup hp
  have hdiv1 : (Monoid.averageOrder (SemidirectPGroup p) : ℝ) /
      (Monoid.averageOrder (NormalAbelianPGroup p) : ℝ) ≤
      1 / (p : ℝ) + ((p : ℝ) - 1) / (Monoid.averageOrder (NormalAbelianPGroup p) : ℝ) := by
    calc
      (Monoid.averageOrder (SemidirectPGroup p) : ℝ) /
          (Monoid.averageOrder (NormalAbelianPGroup p) : ℝ)
          ≤ ((Monoid.averageOrder (NormalAbelianPGroup p) : ℝ) / (p : ℝ) + ((p : ℝ) - 1)) /
              (Monoid.averageOrder (NormalAbelianPGroup p) : ℝ) :=
            div_le_div_of_nonneg_right havg_le hoN_pos.le
      _ = 1 / (p : ℝ) + ((p : ℝ) - 1) / (Monoid.averageOrder (NormalAbelianPGroup p) : ℝ) := by
            field_simp [hoN_pos.ne', hp_pos.ne']
  have hdiv2 : ((p : ℝ) - 1) / (Monoid.averageOrder (NormalAbelianPGroup p) : ℝ) ≤
      2 / (p : ℝ) ^ 2 := by
    calc
      ((p : ℝ) - 1) / (Monoid.averageOrder (NormalAbelianPGroup p) : ℝ)
          ≤ (p : ℝ) / ((p : ℝ) ^ 3 / 2) :=
            div_le_div₀ (by positivity) (by linarith) (by positivity) hhalf
      _ = 2 / (p : ℝ) ^ 2 := by
            field_simp [hp_pos.ne']
  linarith

/-- Membership of $o(G_p) / o(N_p)$ in $O_{\mathcal{N}}$ for every prime $p$. -/
theorem semidirectPGroup_ratio_mem_nilpotent {p : ℕ} (hp : p.Prime) :
    (Monoid.averageOrder (SemidirectPGroup p) : ℝ) /
      (Monoid.averageOrder (NormalAbelianPGroup p) : ℝ) ∈
        avgOrderRatioSet.{u} FiniteNilpotentClass := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 3) := ⟨pow_ne_zero 3 hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have : Finite (SemidirectPGroup p) :=
    Finite.of_equiv _ (semidirectPGroupEquivProd p).symm
  have : Group.IsNilpotent (SemidirectPGroup p) :=
    (isPGroup_semidirectPGroup hp).isNilpotent
  let H : Subgroup (SemidirectPGroup p) :=
    (SemidirectProduct.inl : NormalAbelianPGroup p →* SemidirectPGroup p).range
  let e : NormalAbelianPGroup p ≃* H :=
    MonoidHom.ofInjective SemidirectProduct.inl_injective
  have havg : Monoid.averageOrder (NormalAbelianPGroup p) = Monoid.averageOrder H :=
    Monoid.averageOrder_congr e
  rw [havg]
  exact mem_avgOrderRatioSet_nilpotent_of_type.{u} H

/-- Convergence $\lim_{n \to \infty} o(G_{p_n}) / o(N_{p_n}) = 0$. -/
theorem tendsto_semidirectPGroup_ratio_zero :
    Tendsto
      (fun n ↦
        (Monoid.averageOrder (SemidirectPGroup (nthPrime n)) : ℝ) /
          (Monoid.averageOrder (NormalAbelianPGroup (nthPrime n)) : ℝ))
      atTop (𝓝 0) := by
  have hp_atTop : Tendsto (fun n ↦ (nthPrime n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact_mod_cast (le_trans (Nat.le_succ n) (add_one_le_nthPrime hn))
  have h1 : Tendsto (fun n ↦ 1 / (nthPrime n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hp_atTop
  have h2 : Tendsto (fun n ↦ 2 / (nthPrime n : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hp_atTop)
  have hsum : Tendsto (fun n ↦ 1 / (nthPrime n : ℝ) + 2 / (nthPrime n : ℝ) ^ 2) atTop (𝓝 0) := by
    simpa using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum ?_ ?_
  · intro n
    have : NeZero (nthPrime n) := ⟨(nthPrime_prime n).ne_zero⟩
    have : NeZero (nthPrime n ^ 3) := ⟨pow_ne_zero 3 (nthPrime_prime n).ne_zero⟩
    have : Finite (NormalAbelianPGroup (nthPrime n)) :=
      Finite.of_equiv _ (zeroSumCubeEquivFin _ (nthPrime_prime n)).toEquiv.symm
    have : Finite (SemidirectPGroup (nthPrime n)) :=
      Finite.of_equiv _ (semidirectPGroupEquivProd _).symm
    have hG : (0 : ℝ) ≤ (Monoid.averageOrder (SemidirectPGroup (nthPrime n)) : ℝ) :=
      Rat.cast_nonneg.mpr (Monoid.averageOrder_pos _).le
    have hN : (0 : ℝ) ≤ (Monoid.averageOrder (NormalAbelianPGroup (nthPrime n)) : ℝ) :=
      Rat.cast_nonneg.mpr (Monoid.averageOrder_pos _).le
    exact div_nonneg hG hN
  · intro n
    exact semidirectPGroup_ratio_le (nthPrime_prime n)

/-- Strict bound $o(G_p) / o(N_p) < 1$ for every prime $p \ge 3$. -/
theorem semidirectPGroup_ratio_lt_one_of_three_le {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (Monoid.averageOrder (SemidirectPGroup p) : ℝ) /
      (Monoid.averageOrder (NormalAbelianPGroup p) : ℝ) < 1 := by
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hle := semidirectPGroup_ratio_le hp
  have h1 : 1 / (p : ℝ) ≤ 1 / 3 :=
    one_div_le_one_div_of_le (by norm_num) hpR
  have h2 : 2 / (p : ℝ) ^ 2 ≤ 2 / 9 := by
    have hsq : (9 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsq
  linarith

end SemidirectConstruction

end Papers.arxiv_2303_04886
