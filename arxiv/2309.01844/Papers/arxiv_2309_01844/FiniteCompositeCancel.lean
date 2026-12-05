module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Layth Al-Hellawi, Rachael Alvir, Barbara F.
   Csima, Xinyue Xie, "Effectiveness of Walker's Cancellation Theorem", arXiv:2309.01844,
   https://arxiv.org/abs/2309.01844. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01844.FiniteCyclicCancellation
public import Papers.arxiv_2309_01844.FinitePrimePowerCancel
public import Papers.arxiv_2309_01844.NumberedGroups
import PaperLib.Computability.Primrec.Arithmetic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Computability.Primrec.Bitwise

/-!
# Computable Composite Finite Cyclic Cancellation

Uniform computable cancellation for arbitrary finite cyclic summands
$A \simeq_+ \mathbb{Z}_n \simeq_+ B$ ($n > 0$) in numbered computable abelian groups
$\mathcal{G}_e$, via primitive recursive prime-power factorization, Chinese Remainder internal
direct-sum decomposition, and iterative prime-power cancellation (`cancelPrimePowListIndex`),
formalizing the finite cyclic cancellation theorem of Layth Al-Hellawi, Rachael Alvir,
Barbara F. Csima, and Xinyue Xie, *"Effectiveness of Walker's Cancellation Theorem"*
(`arXiv:2309.01844`, `Draft2.tex`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2309_01844.cancelCompositeCyclicIndex`,
  `Papers.arxiv_2309_01844.computable_cancelCompositeCyclicIndex`,
  `Papers.arxiv_2309_01844.isGroupIsoIndex_cancelCompositeCyclicIndex`: uniform computable
  cancellation for finite cyclic summands $A \simeq_+ \mathbb{Z}_n \simeq_+ B$ ($n > 0$).

## Source correspondence

- Effective finite cyclic cancellation via prime-power decomposition:
  `Draft2.tex`, lines 108–127 and 415–426 (`arXiv:2309.01844`).

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Lemma 2.2).
-/

public section

namespace Papers.arxiv_2309_01844

open Encodable Denumerable

open scoped DirectSum

/-! ### Primitive recursive prime-power decomposition of `n` -/

private def primesDiv (n : ℕ) : List ℕ :=
  (List.range (n + 1)).filter fun p ↦ decide (p.Prime ∧ p ∣ n)

private theorem primrec_primesDiv : Primrec primesDiv := by
  have hfold : ∀ (n : ℕ) (l : List ℕ),
      l.foldr (fun p acc ↦ if p.Prime ∧ p ∣ n then p :: acc else acc) [] =
        l.filter fun p ↦ decide (p.Prime ∧ p ∣ n) := by
    intro n l
    induction l with
    | nil => rfl
    | cons p l ih =>
      simp only [List.foldr_cons, List.filter_cons, ih]
      by_cases h : p.Prime ∧ p ∣ n <;> simp [h]
  have hpred : PrimrecPred (fun q : ℕ × (ℕ × List ℕ) ↦ q.2.1.Prime ∧ q.2.1 ∣ q.1) :=
    (Primrec.nat_prime.comp (Primrec.fst.comp Primrec.snd)).and
      (Primrec.nat_dvd.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
  have hstep : Primrec₂ (fun (n : ℕ) (pa : ℕ × List ℕ) ↦
      if pa.1.Prime ∧ pa.1 ∣ n then pa.1 :: pa.2 else pa.2) :=
    (Primrec.ite hpred (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)).to₂
  exact (Primrec.list_foldr (Primrec.list_range.comp Primrec.succ)
    (Primrec.const []) hstep).of_eq fun n ↦ hfold n (List.range (n + 1))

private def primePowExp (n p : ℕ) : ℕ :=
  Nat.boundedMin (fun q : ℕ × ℕ ↦ q.1 + 1) (fun q m ↦ ¬ (q.2 ^ (m + 1) ∣ q.1)) (n, p)

private theorem primrec₂_primePowExp : Primrec₂ primePowExp := by
  have hb : Primrec (fun q : ℕ × ℕ ↦ q.1 + 1) := Primrec.succ.comp Primrec.fst
  have hR : PrimrecRel (fun (q : ℕ × ℕ) (m : ℕ) ↦ ¬ (q.2 ^ (m + 1) ∣ q.1)) :=
    PrimrecPred.not <|
      Primrec.nat_dvd.comp
        (Primrec.nat_pow.comp (Primrec.snd.comp Primrec.fst) (Primrec.succ.comp Primrec.snd))
        (Primrec.fst.comp Primrec.fst)
  exact Primrec.nat_boundedMin hb hR

private def primePowPart (n p : ℕ) : ℕ :=
  p ^ primePowExp n p

private theorem primrec₂_primePowPart : Primrec₂ primePowPart :=
  Primrec.nat_pow.comp Primrec.snd primrec₂_primePowExp

private def compositePowers (n : ℕ) : List ℕ :=
  (primesDiv n).map (primePowPart n)

private theorem primrec_compositePowers : Primrec compositePowers :=
  Primrec.list_map primrec_primesDiv primrec₂_primePowPart

private def compositeMults (n : ℕ) : List ℕ :=
  (compositePowers n).map fun q ↦ n / q

private theorem primrec_compositeMults : Primrec compositeMults :=
  Primrec.list_map primrec_compositePowers (Primrec.nat_div.comp Primrec.fst Primrec.snd)

/-! ### Computable composite cyclic cancellation index -/

private noncomputable def cancelCompositeFun
    (p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (x : ℕ) : Part ℕ :=
  let e := p.1; let g := p.2.1; let h := p.2.2.1
  let aGen := p.2.2.2.1; let bGen := p.2.2.2.2.1; let n := p.2.2.2.2.2
  let qs := compositePowers n
  let ms := compositeMults n
  (evalPartMap (fun ea m ↦ evalGroupNSMul ea.1 m ea.2) (e, aGen) ms).bind fun as ↦
    (evalPartMap (fun eb m ↦ evalGroupNSMul eb.1 m eb.2) (e, bGen) ms).bind fun bs ↦
      evalCode (cancelPrimePowListIndex e g h as bs qs) x

private theorem partrec₂_cancelCompositeFun : Partrec₂ cancelCompositeFun := by
  let P := (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ
  have he : Computable (fun p : P ↦ p.1.1) := (Primrec.fst.comp Primrec.fst).to_comp
  have hg : Computable (fun p : P ↦ p.1.2.1) :=
    (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).to_comp
  have hh : Computable (fun p : P ↦ p.1.2.2.1) :=
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).to_comp
  have ha : Computable (fun p : P ↦ p.1.2.2.2.1) :=
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).to_comp
  have hb : Computable (fun p : P ↦ p.1.2.2.2.2.1) :=
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp Primrec.fst))))).to_comp
  have hn : Computable (fun p : P ↦ p.1.2.2.2.2.2) :=
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp Primrec.fst))))).to_comp
  have hqs : Computable (fun p : P ↦ compositePowers p.1.2.2.2.2.2) :=
    primrec_compositePowers.to_comp.comp hn
  have hms : Computable (fun p : P ↦ compositeMults p.1.2.2.2.2.2) :=
    primrec_compositeMults.to_comp.comp hn
  have hnsmul : Partrec₂ (fun (ea : ℕ × ℕ) (m : ℕ) ↦ evalGroupNSMul ea.1 m ea.2) :=
    (partrec_evalGroupNSMul.comp
      ((Primrec.fst.comp Primrec.fst).pair
        (Primrec.snd.pair (Primrec.snd.comp Primrec.fst))).to_comp).to₂.of_eq
      (g := fun r : (ℕ × ℕ) × ℕ ↦ evalGroupNSMul r.1.1 r.2 r.1.2) fun _ ↦ rfl
  have has : Partrec (fun p : P ↦
      evalPartMap (fun ea m ↦ evalGroupNSMul ea.1 m ea.2) (p.1.1, p.1.2.2.2.1)
        (compositeMults p.1.2.2.2.2.2)) :=
    (Partrec₂.comp (partrec₂_evalPartMap hnsmul) (he.pair ha) hms).of_eq
      (g := fun p : P ↦ evalPartMap (fun ea m ↦ evalGroupNSMul ea.1 m ea.2)
        (p.1.1, p.1.2.2.2.1) (compositeMults p.1.2.2.2.2.2)) fun _ ↦ rfl
  have hbs0 : Partrec (fun q : P × List ℕ ↦
      evalPartMap (fun eb m ↦ evalGroupNSMul eb.1 m eb.2) (q.1.1.1, q.1.1.2.2.2.2.1)
        (compositeMults q.1.1.2.2.2.2.2)) :=
    (Partrec₂.comp (partrec₂_evalPartMap hnsmul)
      ((he.pair hb).comp Computable.fst) (hms.comp Computable.fst)).of_eq
      (g := fun q : P × List ℕ ↦ evalPartMap (fun eb m ↦ evalGroupNSMul eb.1 m eb.2)
        (q.1.1.1, q.1.1.2.2.2.2.1) (compositeMults q.1.1.2.2.2.2.2)) fun _ ↦ rfl
  have hbs : Partrec₂ (fun (p : P) (_ : List ℕ) ↦
      evalPartMap (fun eb m ↦ evalGroupNSMul eb.1 m eb.2) (p.1.1, p.1.2.2.2.2.1)
        (compositeMults p.1.2.2.2.2.2)) :=
    hbs0.to₂
  have hidx : Computable (fun r : (P × List ℕ) × List ℕ ↦
      cancelPrimePowListIndex r.1.1.1.1 r.1.1.1.2.1 r.1.1.1.2.2.1 r.1.2 r.2
        (compositePowers r.1.1.1.2.2.2.2.2)) :=
    (computable_cancelPrimePowListIndex.comp
      ((he.comp (Computable.fst.comp Computable.fst)).pair
        ((hg.comp (Computable.fst.comp Computable.fst)).pair
          ((hh.comp (Computable.fst.comp Computable.fst)).pair
            ((Computable.snd.comp Computable.fst).pair
              (Computable.snd.pair
                (hqs.comp (Computable.fst.comp Computable.fst)))))))).of_eq
      (g := fun r : (P × List ℕ) × List ℕ ↦
        cancelPrimePowListIndex r.1.1.1.1 r.1.1.1.2.1 r.1.1.1.2.2.1 r.1.2 r.2
          (compositePowers r.1.1.1.2.2.2.2.2)) fun _ ↦ rfl
  have heval : Partrec₂ (fun (q : P × List ℕ) (bs : List ℕ) ↦
      evalCode (cancelPrimePowListIndex q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.2 bs
        (compositePowers q.1.1.2.2.2.2.2)) q.1.2) :=
    (Partrec₂.comp partrec₂_evalCode hidx
      (Computable.snd.comp (Computable.fst.comp Computable.fst))).to₂.of_eq
      (g := fun r : (P × List ℕ) × List ℕ ↦
        evalCode (cancelPrimePowListIndex r.1.1.1.1 r.1.1.1.2.1 r.1.1.1.2.2.1 r.1.2 r.2
          (compositePowers r.1.1.1.2.2.2.2.2)) r.1.1.2) fun _ ↦ rfl
  exact (has.bind (hbs.bind heval).to₂).to₂.of_eq
    (g := fun p : P ↦ cancelCompositeFun p.1 p.2) fun _ ↦ rfl

private theorem cancelCompositeCyclicIndexSpec :
    ∃ idx : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℕ, Computable idx ∧
      ∀ a x, evalCode (idx a) x = cancelCompositeFun a x :=
  exists_computable_index_of_partrec₂ partrec₂_cancelCompositeFun

/-- Uniformly computes an isomorphism index `G → H` for isomorphic finite cyclic complements
`A ≃+ ZMod n ≃+ B` (`n > 0`) given group index `e`, subgroup indices `g, h`, generator codes
`aGen, bGen`, and order `n`. -/
noncomputable def cancelCompositeCyclicIndex (e g h aGen bGen n : ℕ) : ℕ :=
  cancelCompositeCyclicIndexSpec.choose (e, g, h, aGen, bGen, n)

/-- `cancelCompositeCyclicIndex` is computable in `(e, g, h, aGen, bGen, n)`. -/
theorem computable_cancelCompositeCyclicIndex :
    Computable (fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ ↦
      cancelCompositeCyclicIndex p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) :=
  cancelCompositeCyclicIndexSpec.choose_spec.1

private theorem evalCode_cancelCompositeCyclicIndex_raw (e g h aGen bGen n x : ℕ) :
    evalCode (cancelCompositeCyclicIndex e g h aGen bGen n) x =
      cancelCompositeFun (e, g, h, aGen, bGen, n) x :=
  cancelCompositeCyclicIndexSpec.choose_spec.2 (e, g, h, aGen, bGen, n) x

private theorem primePowPart_def (n p : ℕ) : primePowPart n p = p ^ primePowExp n p := rfl

private theorem compositePowers_def (n : ℕ) :
    compositePowers n = (primesDiv n).map (primePowPart n) := rfl

private theorem compositeMults_def (n : ℕ) :
    compositeMults n = (compositePowers n).map fun q ↦ n / q := rfl

attribute [local irreducible] primesDiv primePowExp primePowPart compositePowers
  compositeMults cancelCompositeFun cancelCompositeCyclicIndex

/-! ### Chinese Remainder decomposition of `ZMod n` and correctness -/

private theorem mem_primesDiv_iff {n p : ℕ} (hn : 0 < n) :
    p ∈ primesDiv n ↔ p.Prime ∧ p ∣ n := by
  rw [primesDiv, List.mem_filter, List.mem_range]
  simp only [decide_eq_true_eq]
  exact ⟨fun ⟨_, hp⟩ ↦ hp, fun ⟨hp, hdvd⟩ ↦ ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hn hdvd), hp, hdvd⟩⟩

private theorem primesDiv_nodup (n : ℕ) : (primesDiv n).Nodup := by
  rw [primesDiv]; exact List.nodup_range.filter _

private theorem primePowExp_eq_factorization {n p : ℕ} (hn : 0 < n) (hp : p.Prime) :
    primePowExp n p = n.factorization p := by
  let k := n.factorization p
  have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
  have hpk1_ndvd : ¬ (p ^ (k + 1) ∣ n) := Nat.pow_succ_factorization_not_dvd hn.ne' hp
  have hpk_le : p ^ k ≤ n := Nat.le_of_dvd hn hpk_dvd
  have hk_lt : k < n + 1 := by
    have h1 : k < 2 ^ k := Nat.lt_two_pow_self
    have h2 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
    omega
  rw [primePowExp]
  have hspec : ¬ (p ^ (Nat.boundedMin (fun q : ℕ × ℕ ↦ q.1 + 1)
      (fun q m ↦ ¬ (q.2 ^ (m + 1) ∣ q.1)) (n, p) + 1) ∣ n) :=
    Nat.boundedMin_spec (b := fun q : ℕ × ℕ ↦ q.1 + 1)
      (R := fun q m ↦ ¬ (q.2 ^ (m + 1) ∣ q.1)) ⟨k, hk_lt, hpk1_ndvd⟩
  have hle : Nat.boundedMin (fun q : ℕ × ℕ ↦ q.1 + 1)
      (fun q m ↦ ¬ (q.2 ^ (m + 1) ∣ q.1)) (n, p) ≤ k :=
    Nat.boundedMin_le_of_lt (b := fun q : ℕ × ℕ ↦ q.1 + 1)
      (R := fun q m ↦ ¬ (q.2 ^ (m + 1) ∣ q.1)) hk_lt hpk1_ndvd
  apply le_antisymm hle
  by_contra hlt
  have hm_lt : Nat.boundedMin (fun q : ℕ × ℕ ↦ q.1 + 1)
      (fun q m ↦ ¬ (q.2 ^ (m + 1) ∣ q.1)) (n, p) + 1 ≤ k := Nat.lt_of_not_ge hlt
  exact hspec (dvd_trans (Nat.pow_dvd_pow p hm_lt) hpk_dvd)

private theorem primePowPart_eq_ordProj {n p : ℕ} (hn : 0 < n) (hp : p.Prime) :
    primePowPart n p = p ^ n.factorization p := by
  rw [primePowPart, primePowExp_eq_factorization hn hp]

private theorem compositePowers_prod {n : ℕ} (hn : 0 < n) :
    (compositePowers n).prod = n := by
  have hmap : (primesDiv n).map (primePowPart n) =
      (primesDiv n).map (fun p ↦ p ^ n.factorization p) :=
    List.map_congr_left fun p hp ↦
      primePowPart_eq_ordProj hn ((mem_primesDiv_iff hn).mp hp).1
  have hfin : (primesDiv n).toFinset = n.factorization.support := by
    ext p
    rw [List.mem_toFinset, mem_primesDiv_iff hn, Nat.support_factorization,
      Nat.mem_primeFactors]
    exact ⟨fun ⟨hp, hdvd⟩ ↦ ⟨hp, hdvd, hn.ne'⟩, fun ⟨hp, hdvd, _⟩ ↦ ⟨hp, hdvd⟩⟩
  rw [compositePowers, hmap, ← List.prod_toFinset _ (primesDiv_nodup n), hfin]
  exact Nat.prod_factorization_pow_eq_self hn.ne'

private theorem coeAddMonoidHom_sum {M : Type*} [AddCommGroup M] {k : ℕ}
    (S : Fin k → AddSubgroup M) (x : ⨁ i, S i) :
    DirectSum.coeAddMonoidHom S x = ∑ i, (x i : M) := by
  conv_lhs => rw [← DirectSum.sum_univ_of x, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ DirectSum.coeAddMonoidHom_of S i (x i)

private theorem zmod_primePow_internal {n : ℕ} (hn : 0 < n) :
    let ps := primesDiv n
    let qf : Fin ps.length → ℕ := fun i ↦ primePowPart n ps[i.1]
    let mf : Fin ps.length → ℕ := fun i ↦ n / qf i
    DirectSum.IsInternal (fun i : Fin ps.length ↦
      AddSubgroup.zmultiples ((mf i : ℕ) : ZMod n)) := by
  intro ps qf mf
  have hnodup := primesDiv_nodup n
  have hp_prime : ∀ i : Fin ps.length, ps[i.1].Prime := fun i ↦
    ((mem_primesDiv_iff hn).mp (List.getElem_mem i.2)).1
  have hq_eq : ∀ i : Fin ps.length, qf i = ps[i.1] ^ n.factorization ps[i.1] := fun i ↦
    primePowPart_eq_ordProj hn (hp_prime i)
  have hq_dvd : ∀ i : Fin ps.length, qf i ∣ n := fun i ↦ by
    rw [hq_eq i]; exact Nat.ordProj_dvd n ps[i.1]
  have hq_pos : ∀ i : Fin ps.length, 0 < qf i := fun i ↦
    Nat.pos_of_dvd_of_pos (hq_dvd i) hn
  have hqm_eq : ∀ i : Fin ps.length, qf i * mf i = n := fun i ↦
    Nat.mul_div_cancel' (hq_dvd i)
  have hcop_self : ∀ i : Fin ps.length, Nat.Coprime (mf i) (qf i) := fun i ↦ by
    have hndvd : ¬ ps[i.1] ∣ mf i := fun hdvd ↦ by
      have hmul : ps[i.1] ^ (n.factorization ps[i.1] + 1) ∣ n := by
        conv_rhs => rw [← hqm_eq i]
        rw [pow_succ, ← hq_eq i]
        exact mul_dvd_mul_left (qf i) hdvd
      exact Nat.pow_succ_factorization_not_dvd hn.ne' (hp_prime i) hmul
    rw [hq_eq i]
    exact ((hp_prime i).coprime_iff_not_dvd.mpr hndvd).symm.pow_right _
  have hcop_pair : ∀ {i j : Fin ps.length}, i ≠ j → Nat.Coprime (qf i) (qf j) := by
    intro i j hij
    have hne : ps[i.1] ≠ ps[j.1] := fun heq ↦ hij (Fin.ext (hnodup.getElem_inj_iff.mp heq))
    rw [hq_eq i, hq_eq j]
    exact ((Nat.coprime_primes (hp_prime i) (hp_prime j)).mpr hne).pow _ _
  have hq_dvd_m : ∀ {i j : Fin ps.length}, i ≠ j → qf i ∣ mf j := fun {i j} hij ↦ by
    have hdvd : qf i ∣ qf j * mf j := by rw [hqm_eq j]; exact hq_dvd i
    exact (hcop_pair hij).dvd_of_dvd_mul_left hdvd
  let S : Fin ps.length → AddSubgroup (ZMod n) := fun i ↦
    AddSubgroup.zmultiples ((mf i : ℕ) : ZMod n)
  have hinj : Function.Injective (DirectSum.coeAddMonoidHom S) := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hy_sum : ∑ j : Fin ps.length, (y j : ZMod n) = 0 :=
      (coeAddMonoidHom_sum S y).symm.trans hy
    apply DirectSum.ext; intro i
    have _ : NeZero (qf i) := ⟨(hq_pos i).ne'⟩
    let ψ : ZMod n →+* ZMod (qf i) := ZMod.castHom (hq_dvd i) (ZMod (qf i))
    have hzero_other : ∀ j : Fin ps.length, j ≠ i → ψ (y j : ZMod n) = 0 := by
      intro j hji
      rcases AddSubgroup.mem_zmultiples_iff.mp (y j).2 with ⟨c, hc⟩
      rw [← hc, map_zsmul, ZMod.castHom_apply, ZMod.cast_natCast (hq_dvd i),
        (ZMod.natCast_eq_zero_iff (mf j) (qf i)).mpr (hq_dvd_m hji.symm), smul_zero]
    have hψ_sum := congrArg ψ hy_sum
    rw [map_sum, map_zero, Finset.sum_eq_single i
      (fun j _ hji ↦ hzero_other j hji) (fun hi ↦ absurd (Finset.mem_univ i) hi)] at hψ_sum
    rcases AddSubgroup.mem_zmultiples_iff.mp (y i).2 with ⟨c, hc⟩
    rw [← hc, map_zsmul, ZMod.castHom_apply, ZMod.cast_natCast (hq_dvd i), zsmul_eq_mul]
      at hψ_sum
    let u := ZMod.unitOfCoprime (mf i) (hcop_self i)
    have hu_val : (mf i : ZMod (qf i)) = (u : ZMod (qf i)) :=
      (ZMod.coe_unitOfCoprime (mf i) (hcop_self i)).symm
    have hc0 : (c : ZMod (qf i)) = 0 := by
      rw [hu_val] at hψ_sum
      have hm := congrArg (· * (↑u⁻¹ : ZMod (qf i))) hψ_sum
      simpa [mul_assoc] using hm
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd c (qf i)).mp hc0 with ⟨r, hr⟩
    have hy0 : (y i : ZMod n) = 0 := by
      rw [← hc, hr, mul_comm, mul_zsmul, natCast_zsmul]
      have hmn : qf i • ((mf i : ℕ) : ZMod n) = 0 := by
        rw [nsmul_eq_mul, ← Nat.cast_mul, hqm_eq i, ZMod.natCast_self]
      rw [hmn, smul_zero]
    exact Subtype.ext hy0
  have hordZ : ∀ i : Fin ps.length, addOrderOf ((mf i : ℕ) : ZMod n) = qf i := fun i ↦ by
    rw [ZMod.addOrderOf_coe (mf i) hn.ne',
      Nat.gcd_eq_right (Nat.div_dvd_of_dvd (hq_dvd i)),
      Nat.div_div_self (hq_dvd i) hn.ne']
  have _ : NeZero n := ⟨hn.ne'⟩
  have _ : ∀ i : Fin ps.length, Finite (S i) := fun i ↦ Subtype.finite
  let eDF : (⨁ i : Fin ps.length, S i) ≃ (∀ i : Fin ps.length, S i) :=
    DFinsupp.equivFunOnFintype
  have _ : Finite (⨁ i : Fin ps.length, S i) := Finite.of_equiv _ eDF.symm
  have hcard : Nat.card (⨁ i : Fin ps.length, S i) = Nat.card (ZMod n) := by
    rw [Nat.card_congr eDF, Nat.card_pi, Nat.card_zmod]
    have hsi : ∀ i : Fin ps.length, Nat.card (S i) = qf i := fun i ↦ by
      rw [Nat.card_zmultiples, hordZ i]
    rw [Finset.prod_congr rfl fun i _ ↦ hsi i, ← List.prod_ofFn]
    have hofFn : List.ofFn qf = compositePowers n := by
      rw [compositePowers_def]
      apply List.ext_getElem (by simp; rfl)
      intro i hi1 hi2
      simp [qf]; rfl
    rw [hofFn, compositePowers_prod hn]
  have _ : Fintype (⨁ i : Fin ps.length, S i) := Fintype.ofFinite _
  have hbij : Function.Bijective (DirectSum.coeAddMonoidHom S) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hinj, by rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, hcard]⟩
  exact ⟨hinj, hbij.surjective⟩

private theorem isInternal_map_equiv {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {m n : ℕ} (hmn : m = n) (e : M ≃+ N) {S : Fin m → AddSubgroup M} {T : Fin n → AddSubgroup N}
    (hST : ∀ i : Fin m, (S i).map e.toAddMonoidHom = T (Fin.cast hmn i))
    (hS : DirectSum.IsInternal S) : DirectSum.IsInternal T := by
  subst hmn
  refine ⟨(injective_iff_map_eq_zero _).mpr fun y hy ↦ ?_, fun b ↦ ?_⟩
  · have hy_sum : ∑ i, (y i : N) = 0 := (coeAddMonoidHom_sum T y).symm.trans hy
    have hmem : ∀ i, e.symm (y i : N) ∈ S i := fun i ↦ by
      have h1 : (y i : N) ∈ (S i).map e.toAddMonoidHom := by rw [hST i]; exact (y i).2
      rcases h1 with ⟨x, hx, hxy⟩; simpa [← hxy] using hx
    let x : ⨁ i, S i :=
      DirectSum.mk (fun i : Fin m ↦ ↥(S i)) Finset.univ fun i ↦ ⟨e.symm (y i : N), hmem i⟩
    have hxi_val (i : Fin m) : (x i : M) = e.symm (y i : N) := by
      dsimp [x]; rw [DirectSum.mk_apply_of_mem (Finset.mem_univ i)]
    have hx0 : DirectSum.coeAddMonoidHom S x = 0 := by
      rw [coeAddMonoidHom_sum]
      have hsum : ∑ i, (x i : M) = e.symm (∑ i, (y i : N)) := by
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ hxi_val i
      rw [hsum, hy_sum, map_zero]
    have hxe : x = 0 := hS.injective hx0
    apply DirectSum.ext; intro i
    have hxi : (x i : M) = 0 := congrArg Subtype.val (congrArg (fun d : ⨁ i, S i ↦ d i) hxe)
    rw [hxi_val i] at hxi
    exact Subtype.ext (e.symm.injective (by simpa using hxi))
  · obtain ⟨x, hx⟩ := hS.surjective (e.symm b)
    have hx_sum : ∑ i, (x i : M) = e.symm b := (coeAddMonoidHom_sum S x).symm.trans hx
    let y : ⨁ i, T i := DirectSum.mk (fun i : Fin m ↦ ↥(T i)) Finset.univ fun i ↦
      ⟨e (x i : M), hST i ▸ ⟨(x i : M), (x i).2, rfl⟩⟩
    have hyi_val (i : Fin m) : (y i : N) = e (x i : M) := by
      dsimp [y]; rw [DirectSum.mk_apply_of_mem (Finset.mem_univ i)]
    refine ⟨y, ?_⟩
    rw [coeAddMonoidHom_sum]
    have hsum : ∑ i, (y i : N) = e (∑ i, (x i : M)) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ hyi_val i
    rw [hsum, hx_sum, e.apply_symm_apply]

/-- `cancelCompositeCyclicIndex` computes an additive isomorphism `G ≃+ H` whenever
`A ≃+ ZMod n` and `B ≃+ ZMod n` (`0 < n`) are finite cyclic complements of `G` and `H` in
`CompGroup he`. -/
theorem isGroupIsoIndex_cancelCompositeCyclicIndex {e g h n : ℕ} (hn : 0 < n)
    (he : IsCompAbelianGroupIndex e) (hg : IsCompSubgroupIndex he g)
    (hh : IsCompSubgroupIndex he h) {A B : AddSubgroup (CompGroup he)}
    (hAG : IsCompl A (compSubgroup he hg)) (hBH : IsCompl B (compSubgroup he hh))
    (eA : ZMod n ≃+ A) (eB : ZMod n ≃+ B) :
    IsGroupIsoIndex he hg hh
      (cancelCompositeCyclicIndex e g h (eA 1).1.val (eB 1).1.val n) := by
  let ps := primesDiv n
  let qs := compositePowers n
  let ms := compositeMults n
  let qf : Fin ps.length → ℕ := fun i ↦ primePowPart n ps[i.1]
  let mf : Fin ps.length → ℕ := fun i ↦ n / qf i
  let zf : Fin ps.length → ZMod n := fun i ↦ ((mf i : ℕ) : ZMod n)
  let af : Fin ps.length → A := fun i ↦ eA (zf i)
  let bf : Fin ps.length → B := fun i ↦ eB (zf i)
  let as : List (CompGroup he) := List.ofFn fun i : Fin ps.length ↦ (af i : CompGroup he)
  let bs : List (CompGroup he) := List.ofFn fun i : Fin ps.length ↦ (bf i : CompGroup he)
  have hIntZ := zmod_primePow_internal hn
  have hordZ : ∀ i : Fin ps.length, addOrderOf (zf i) = qf i := fun i ↦ by
    have hq_dvd : qf i ∣ n := by
      dsimp only [qf]
      rw [primePowPart_eq_ordProj hn ((mem_primesDiv_iff hn).mp (List.getElem_mem i.2)).1]
      exact Nat.ordProj_dvd n ps[i.1]
    rw [ZMod.addOrderOf_coe (mf i) hn.ne',
      Nat.gcd_eq_right (Nat.div_dvd_of_dvd hq_dvd),
      Nat.div_div_self hq_dvd hn.ne']
  have hIntA_raw : DirectSum.IsInternal
      (fun idx : Fin (ps.length + 0) ↦ AddSubgroup.zmultiples (Fin.append af finZeroElim idx)) :=
    isInternal_map_equiv (Nat.add_zero ps.length).symm eA (fun i ↦ by
      ext y
      have happ : Fin.append af finZeroElim (Fin.cast (Nat.add_zero ps.length).symm i) = af i :=
        Fin.append_left af finZeroElim i
      rw [happ, AddSubgroup.mem_map, AddSubgroup.mem_zmultiples_iff]
      refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
      · rcases AddSubgroup.mem_zmultiples_iff.mp hx with ⟨z, rfl⟩
        exact ⟨z, by rw [← hxy, map_zsmul]; rfl⟩
      · exact ⟨z • zf i, ⟨z, rfl⟩, by rw [map_zsmul]; exact hz⟩) hIntZ
  have hIntB_raw : DirectSum.IsInternal
      (fun idx : Fin (ps.length + 0) ↦ AddSubgroup.zmultiples (Fin.append bf finZeroElim idx)) :=
    isInternal_map_equiv (Nat.add_zero ps.length).symm eB (fun i ↦ by
      ext y
      have happ : Fin.append bf finZeroElim (Fin.cast (Nat.add_zero ps.length).symm i) = bf i :=
        Fin.append_left bf finZeroElim i
      rw [happ, AddSubgroup.mem_map, AddSubgroup.mem_zmultiples_iff]
      refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
      · rcases AddSubgroup.mem_zmultiples_iff.mp hx with ⟨z, rfl⟩
        exact ⟨z, by rw [← hxy, map_zsmul]; rfl⟩
      · exact ⟨z • zf i, ⟨z, rfl⟩, by rw [map_zsmul]; exact hz⟩) hIntZ
  have hIntA : IsInternalListTail as (compSubgroup he hg) ⊤ := by
    simpa [as] using isInternalListTail_of_isInternal_append hAG af finZeroElim hIntA_raw
  have hIntB : IsInternalListTail bs (compSubgroup he hh) ⊤ := by
    simpa [bs] using isInternalListTail_of_isInternal_append hBH bf finZeroElim hIntB_raw
  have has_len : as.length = ps.length := by simp [as]
  have hbs_len : bs.length = ps.length := by simp [bs]
  have hqs_len : qs.length = ps.length := by
    dsimp only [qs, ps]; rw [compositePowers_def, List.length_map]
  have hms_len : ms.length = ps.length := by
    dsimp only [ms, ps]
    rw [compositeMults_def, compositePowers_def, List.length_map, List.length_map]
  have hord : ∀ (i : ℕ) (hi : i < as.length), ∃ p k : ℕ, p.Prime ∧
      qs[i]'(hqs_len.trans has_len.symm ▸ hi) = p ^ k ∧
      addOrderOf as[i] = p ^ k ∧
      addOrderOf (bs[i]'(hbs_len.trans has_len.symm ▸ hi)) = p ^ k := by
    intro i hi
    have hi_ps : i < ps.length := has_len ▸ hi
    refine ⟨ps[i], primePowExp n ps[i],
      ((mem_primesDiv_iff hn).mp (List.getElem_mem hi_ps)).1, ?_, ?_, ?_⟩
    · dsimp only [qs, ps]
      simp only [compositePowers_def, List.getElem_map, primePowPart_def]
    · have has_i : as[i] = (af ⟨i, hi_ps⟩ : CompGroup he) := by simp [as]
      rw [has_i, ← AddSubgroup.addOrderOf_mk (af ⟨i, hi_ps⟩).1 (af ⟨i, hi_ps⟩).2,
        Subtype.coe_eta, AddEquiv.addOrderOf_eq, hordZ ⟨i, hi_ps⟩]
      dsimp only [qf]; rw [primePowPart_def]
    · have hbs_i : bs[i]'(hbs_len.trans has_len.symm ▸ hi) =
          (bf ⟨i, hi_ps⟩ : CompGroup he) := by simp [bs]
      rw [hbs_i, ← AddSubgroup.addOrderOf_mk (bf ⟨i, hi_ps⟩).1 (bf ⟨i, hi_ps⟩).2,
        Subtype.coe_eta, AddEquiv.addOrderOf_eq, hordZ ⟨i, hi_ps⟩]
      dsimp only [qf]; rw [primePowPart_def]
  have hlist := isGroupIsoIndex_cancelPrimePowListIndex he hg hh as bs qs
    (hbs_len.trans has_len.symm) (hqs_len.trans has_len.symm) hIntA hIntB hord
  obtain ⟨φ, hφ⟩ := (isGroupIsoIndex_def he hg hh _).mp hlist
  have hmapA : evalPartMap (fun ea m ↦ evalGroupNSMul ea.1 m ea.2) (e, (eA 1).1.val) ms =
      Part.some (as.map CompGroup.val) := by
    have hms_eq : ms.map (fun m ↦ (m • (eA 1 : CompGroup he)).val) = as.map CompGroup.val := by
      apply List.ext_getElem (by simp [hms_len, has_len])
      intro i hi1 hi2
      have hi_ps : i < ps.length := by simpa [as] using hi2
      have hms_i : ms[i]'(hms_len ▸ hi_ps) = mf ⟨i, hi_ps⟩ := by
        dsimp only [ms, mf, qf, ps]
        simp only [compositeMults_def, compositePowers_def, List.getElem_map]
      have has_i : as[i] = (af ⟨i, hi_ps⟩ : CompGroup he) := by simp [as]
      simp only [List.getElem_map, hms_i, has_i]
      have haf_eq : (af ⟨i, hi_ps⟩ : CompGroup he) = mf ⟨i, hi_ps⟩ • (eA 1 : CompGroup he) := by
        change (eA (zf ⟨i, hi_ps⟩) : CompGroup he) = _
        have hzf : zf ⟨i, hi_ps⟩ = mf ⟨i, hi_ps⟩ • (1 : ZMod n) := by
          simp [zf]
        rw [hzf, map_nsmul, AddSubgroup.coe_nsmul]
      rw [haf_eq]
    rw [← hms_eq]
    exact evalPartMap_eq (f := fun ea m ↦ evalGroupNSMul ea.1 m ea.2)
      (a := (e, (eA 1).1.val)) (g := fun m ↦ (m • (eA 1 : CompGroup he)).val)
      fun m _ ↦ evalGroupNSMul_val he m (eA 1 : CompGroup he)
  have hmapB : evalPartMap (fun eb m ↦ evalGroupNSMul eb.1 m eb.2) (e, (eB 1).1.val) ms =
      Part.some (bs.map CompGroup.val) := by
    have hms_eq : ms.map (fun m ↦ (m • (eB 1 : CompGroup he)).val) = bs.map CompGroup.val := by
      apply List.ext_getElem (by simp [hms_len, hbs_len])
      intro i hi1 hi2
      have hi_ps : i < ps.length := by simpa [bs] using hi2
      have hms_i : ms[i]'(hms_len ▸ hi_ps) = mf ⟨i, hi_ps⟩ := by
        dsimp only [ms, mf, qf, ps]
        simp only [compositeMults_def, compositePowers_def, List.getElem_map]
      have hbs_i : bs[i] = (bf ⟨i, hi_ps⟩ : CompGroup he) := by simp [bs]
      simp only [List.getElem_map, hms_i, hbs_i]
      have hbf_eq : (bf ⟨i, hi_ps⟩ : CompGroup he) = mf ⟨i, hi_ps⟩ • (eB 1 : CompGroup he) := by
        change (eB (zf ⟨i, hi_ps⟩) : CompGroup he) = _
        have hzf : zf ⟨i, hi_ps⟩ = mf ⟨i, hi_ps⟩ • (1 : ZMod n) := by
          simp [zf]
        rw [hzf, map_nsmul, AddSubgroup.coe_nsmul]
      rw [hbf_eq]
    rw [← hms_eq]
    exact evalPartMap_eq (f := fun eb m ↦ evalGroupNSMul eb.1 m eb.2)
      (a := (e, (eB 1).1.val)) (g := fun m ↦ (m • (eB 1 : CompGroup he)).val)
      fun m _ ↦ evalGroupNSMul_val he m (eB 1 : CompGroup he)
  rw [isGroupIsoIndex_def]
  refine ⟨φ, fun x ↦ ?_⟩
  rw [evalCode_cancelCompositeCyclicIndex_raw, cancelCompositeFun]
  dsimp only
  change (evalPartMap (fun ea m ↦ evalGroupNSMul ea.1 m ea.2) (e, (eA 1).1.val) ms).bind
      (fun as' ↦
        (evalPartMap (fun eb m ↦ evalGroupNSMul eb.1 m eb.2) (e, (eB 1).1.val) ms).bind
          fun bs' ↦ evalCode (cancelPrimePowListIndex e g h as' bs' qs) x.1.val) = _
  rw [hmapA, Part.bind_some, hmapB, Part.bind_some]
  exact hφ x

end Papers.arxiv_2309_01844
