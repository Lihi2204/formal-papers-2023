module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Kenison, Klara Nosan, Mahsa
   Shirmohammadi, James Worrell, "The Membership Problem for Hypergeometric Sequences with
   Quadratic Parameters", arXiv:2303.09204, https://arxiv.org/abs/2303.09204. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09204.Defs
public import Papers.arxiv_2303_09204.Computability
public import Papers.arxiv_2303_09204.StandardForm
public import Papers.arxiv_2303_09204.HenselMoll
public import Papers.arxiv_2303_09204.KroneckerCert
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic

/-!
# Decidability for `p`-Asymmetric Hypergeometric Recurrences (Lemma 9)

This module formalizes Lemma 9 (`lem-p-assym`, `main.tex:620-624`) of Kenison, Nosan,
Shirmohammadi, and Worrell (`arXiv:2303.09204`) via an explicit `Primrec₂` refutation
certificate `pAsymmCert` combining Bezout separability witnesses modulo `p` with Proposition 4
(`prop_moll`).

## Main definitions and results

- `Papers.arxiv_2303_09204.pAsymmCert`, `primrec₂_pAsymmCert`, `pAsymmCert_sound`,
  `pAsymmCert_complete`: sound and complete `Primrec₂` refutation certificate for `p`-asymmetric
  recurrences.
- `Papers.arxiv_2303_09204.lem_p_assym`: Lemma 9 (`main.tex:620-624`).
-/

namespace Papers.arxiv_2303_09204

open Polynomial

public section

/-! ### Part 1: Computable `p`-Asymmetry Certificate & Lemma 9 (`lem-p-assym`) -/

private def polyListProd (l : List (List ℤ)) : List ℤ :=
  l.foldl polyListMul [1]

private lemma listToPoly_polyListProd (l : List (List ℤ)) :
    listToPoly (polyListProd l) = (l.map listToPoly).prod := by
  have haux : ∀ (ls : List (List ℤ)) (acc : List ℤ),
      listToPoly (ls.foldl polyListMul acc) = listToPoly acc * (ls.map listToPoly).prod := by
    intro ls
    induction ls with
    | nil => intro acc; simp
    | cons a t ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, listToPoly_polyListMul]
      ring
  simpa [polyListProd] using haux l [1]

private lemma primrec_polyListProd : Primrec polyListProd := by
  unfold polyListProd
  exact Primrec.list_foldl Primrec.id (Primrec.const [(1 : ℤ)])
    (Primrec.to₂ (primrec₂_polyListMul.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)))

private def polyListEq (l₁ l₂ : List ℤ) : Bool :=
  (List.range (max l₁.length l₂.length)).all
    (fun i ↦ decide (polyListCoeff l₁ i = polyListCoeff l₂ i))

private lemma polyListEq_eq_true_iff (l₁ l₂ : List ℤ) :
    polyListEq l₁ l₂ = true ↔ listToPoly l₁ = listToPoly l₂ := by
  unfold polyListEq
  rw [List.all_eq_true]
  constructor
  · intro hall
    ext k
    by_cases hk : k < max l₁.length l₂.length
    · rw [← polyListCoeff_eq, ← polyListCoeff_eq]
      exact of_decide_eq_true (hall k (List.mem_range.mpr hk))
    · rw [listToPoly_coeff, listToPoly_coeff, List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : l₁.length ≤ k),
        List.getElem?_eq_none (by omega : l₂.length ≤ k)]
  · intro heq k _
    apply decide_eq_true
    rw [polyListCoeff_eq, polyListCoeff_eq, heq]

private lemma primrec₂_polyListEq : Primrec₂ polyListEq := by
  change Primrec (fun p : List ℤ × List ℤ ↦ polyListEq p.1 p.2)
  have hiff : ∀ p : List ℤ × List ℤ,
      (∀ i ∈ List.range (max p.1.length p.2.length),
        polyListCoeff p.1 i = polyListCoeff p.2 i) ↔
      polyListEq p.1 p.2 = true := by
    intro p; unfold polyListEq; rw [List.all_eq_true]; simp
  have hR : PrimrecRel (fun (i : ℕ) (p : List ℤ × List ℤ) ↦
      polyListCoeff p.1 i = polyListCoeff p.2 i) :=
    Primrec.eq.comp
      (primrec₂_polyListCoeff.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
      (primrec₂_polyListCoeff.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
  have hmax : Primrec (fun p : List ℤ × List ℤ ↦ max p.1.length p.2.length) :=
    Primrec.nat_max.comp (Primrec.list_length.comp Primrec.fst)
      (Primrec.list_length.comp Primrec.snd)
  have hpred : PrimrecPred (fun p : List ℤ × List ℤ ↦ polyListEq p.1 p.2 = true) :=
    ((PrimrecRel.forall_mem_list hR).comp (Primrec.list_range.comp hmax) Primrec.id).of_eq hiff
  exact (PrimrecPred.decide hpred).of_eq (fun p ↦ by simp)

/-- Count distinct roots modulo `p` of a polynomial list `l`. -/
def numRootsModList (p : ℕ) (l : List ℤ) : ℕ :=
  (List.range p).foldl
    (fun acc (r : ℕ) ↦ acc + if intModNat (polyListEval l (r : ℤ)) p = 0 then 1 else 0) 0

private lemma primrec₂_numRootsModList : Primrec₂ numRootsModList := by
  change Primrec (fun x : ℕ × List ℤ ↦ numRootsModList x.1 x.2)
  unfold numRootsModList
  exact Primrec.list_foldl
    (Primrec.list_range.comp Primrec.fst)
    (Primrec.const 0)
    (Primrec.to₂ (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.ite
        (Primrec.eq.comp
          (primrec₂_intModNat.comp
            (primrec₂_polyListEval.comp (Primrec.snd.comp Primrec.fst)
              (primrec_int_ofNat.comp (Primrec.snd.comp Primrec.snd)))
            (Primrec.fst.comp Primrec.fst))
          (Primrec.const 0))
        (Primrec.const 1)
        (Primrec.const 0))))

private lemma numRootsModList_eq_card_filter (p : ℕ) (l : List ℤ) :
    numRootsModList p l =
      ((Finset.range p).filter (fun r : ℕ ↦ intModNat (polyListEval l (r : ℤ)) p = 0)).card := by
  have haux : ∀ n : ℕ,
      (List.range n).foldl
        (fun acc (r : ℕ) ↦ acc + if intModNat (polyListEval l (r : ℤ)) p = 0 then 1 else 0) 0 =
        ((Finset.range n).filter
          (fun r : ℕ ↦ intModNat (polyListEval l (r : ℤ)) p = 0)).card := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        Finset.range_add_one, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp)]
      · simp
  exact haux p

/-- For a separable polynomial modulo prime `p`, `numRootsModList` equals `numRootsMod`. -/
theorem numRootsModList_eq_numRootsMod {p : ℕ} (hp : p.Prime) {l : List ℤ}
    (hsep : ((listToPoly l).map (Int.castRingHom (ZMod p))).Separable) :
    numRootsModList p l = numRootsMod (listToPoly l) p := by
  have : Fact p.Prime := ⟨hp⟩
  set q := (listToPoly l).map (Int.castRingHom (ZMod p))
  rw [numRootsMod_of_prime, numRootsModList_eq_card_filter,
    ← Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep)]
  refine Finset.card_bij (fun (r : ℕ) _ ↦ (r : ZMod p)) ?_ ?_ ?_
  · intro r hr
    rcases Finset.mem_filter.mp hr with ⟨_, hmod⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsep.ne_zero, Polynomial.IsRoot.def]
    have hdvd : (p : ℤ) ∣ (listToPoly l).eval (r : ℤ) := by
      have h1 := (intModNat_eq_zero_iff hp.pos).mp hmod
      rwa [polyListEval_eq_eval] at h1
    have hzero : (((listToPoly l).eval (r : ℤ) : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
    simpa [q, Polynomial.eval_map, Polynomial.eval₂_at_intCast] using hzero
  · intro r₁ hr₁ r₂ hr₂ heq
    have h1 : r₁ < p := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
    have h2 : r₂ < p := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
    have hv := congr_arg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv
    exact hv
  · intro x hx
    refine ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr x.val_lt, ?_⟩,
      ZMod.natCast_zmod_val x⟩
    rw [intModNat_eq_zero_iff hp.pos, polyListEval_eq_eval, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h1 : (((listToPoly l).eval ((x.val : ℕ) : ℤ) : ℤ) : ZMod p) = q.eval x := by
      have h2 := Polynomial.eval_map (Int.castRingHom (ZMod p))
        (x := (((x.val : ℕ) : ℤ) : ZMod p)) (p := listToPoly l)
      have h3 : (Int.castRingHom (ZMod p)) ((listToPoly l).eval ((x.val : ℕ) : ℤ)) =
          (listToPoly l).eval₂ (Int.castRingHom (ZMod p))
            ((Int.castRingHom (ZMod p)) ((x.val : ℕ) : ℤ)) :=
        Polynomial.hom_eval₂ (listToPoly l) (RingHom.id ℤ)
          (Int.castRingHom (ZMod p)) ((x.val : ℕ) : ℤ)
      simpa [q] using h3.trans h2.symm
    rw [h1]
    exact (Polynomial.mem_roots hsep.ne_zero).mp (Multiset.mem_toFinset.mp hx)

private lemma numRootsMod_C_mul_list_prod' {c : ℤ} {qs : List ℤ[X]} {p : ℕ} [Fact p.Prime]
    (hc : ¬ (p : ℤ) ∣ c) (hqs : ∀ q ∈ qs, (q.map (Int.castRingHom (ZMod p))).Separable) :
    numRootsMod (C c * qs.prod) p = (qs.map (fun q ↦ numRootsMod q p)).sum := by
  set φ := Int.castRingHom (ZMod p)
  have hc_ne : φ c ≠ 0 := by
    simpa [φ, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd] using hc
  have hprod_ne : ∀ l : List ℤ[X], (∀ q ∈ l, (q.map φ).Separable) → (l.prod.map φ) ≠ 0 := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.prod_cons, Polynomial.map_mul]
      exact mul_ne_zero (hl a (by simp)).ne_zero (ih fun q hq ↦ hl q (by simp [hq]))
  rw [numRootsMod_of_prime, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.roots_C_mul _ hc_ne]
  clear hc hc_ne
  induction qs with
  | nil => simp
  | cons a t ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons, Polynomial.map_mul]
    have ha_ne : (a.map φ) ≠ 0 := (hqs a (by simp)).ne_zero
    have ht_ne : (t.prod.map φ) ≠ 0 := hprod_ne t (fun q hq ↦ hqs q (by simp [hq]))
    rw [Polynomial.roots_mul (mul_ne_zero ha_ne ht_ne), Multiset.card_add,
      ← numRootsMod_of_prime, ih (fun q hq ↦ hqs q (by simp [hq]))]

private lemma isHenselPrime_mul_iff {f g : ℤ[X]} {p : ℕ} (hp : p.Prime) :
    IsHenselPrime (f * g) p → IsHenselPrime f p ∧ IsHenselPrime g p := by
  intro hfg
  rcases (isHenselPrime_iff (f * g) p).mp hfg with ⟨_, hfg_nz, hdiscr⟩
  have : Fact p.Prime := ⟨hp⟩
  rw [Polynomial.map_mul] at hfg_nz
  refine ⟨(isHenselPrime_iff f p).mpr ⟨hp, left_ne_zero_of_mul hfg_nz,
      fun q hq hqf ↦ hdiscr q hq (dvd_mul_of_dvd_left hqf g)⟩,
    (isHenselPrime_iff g p).mpr ⟨hp, right_ne_zero_of_mul hfg_nz,
      fun q hq hqg ↦ hdiscr q hq (dvd_mul_of_dvd_right hqg f)⟩⟩

private abbrev PAsymmFactor := List ℤ × List ℤ × List ℤ
private abbrev PAsymmWitness := ℕ × ℤ × List PAsymmFactor × ℤ × List PAsymmFactor

private def bezoutCheck (p : ℕ) (t : PAsymmFactor) : Bool :=
  polyListEqMod (polyListAdd (polyListMul t.2.1 t.1) (polyListMul t.2.2 (polyListDeriv t.1))) [1] p

private lemma primrec₂_bezoutCheck : Primrec₂ bezoutCheck := by
  change Primrec (fun x : ℕ × PAsymmFactor ↦ bezoutCheck x.1 x.2)
  unfold bezoutCheck
  have h1 : Primrec (fun x : ℕ × PAsymmFactor ↦ polyListMul x.2.2.1 x.2.1) :=
    primrec₂_polyListMul.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.fst.comp Primrec.snd)
  have h2 : Primrec (fun x : ℕ × PAsymmFactor ↦ polyListMul x.2.2.2 (polyListDeriv x.2.1)) :=
    primrec₂_polyListMul.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
      (primrec_polyListDeriv.comp (Primrec.fst.comp Primrec.snd))
  exact primrec_polyListEqMod.comp
    (Primrec.pair (Primrec.pair (primrec₂_polyListAdd.comp h1 h2) (Primrec.const [(1 : ℤ)]))
      Primrec.fst)

private lemma separable_of_bezoutCheck {p : ℕ} (hp : p.Prime) {t : PAsymmFactor}
    (hb : bezoutCheck p t = true) :
    ((listToPoly t.1).map (Int.castRingHom (ZMod p))).Separable := by
  have heq := (polyListEqMod_eq_true_iff hp.pos).mp hb
  rw [listToPoly_polyListAdd, listToPoly_polyListMul, listToPoly_polyListMul,
    listToPoly_polyListDeriv, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
    ← Polynomial.derivative_map] at heq
  have h1 : (listToPoly [(1 : ℤ)]).map (Int.castRingHom (ZMod p)) = 1 := by simp
  rw [h1] at heq
  exact ⟨(listToPoly t.2.1).map (Int.castRingHom (ZMod p)),
    (listToPoly t.2.2).map (Int.castRingHom (ZMod p)), heq⟩

private noncomputable def pAsymmCheck (inst : HypergeometricInput) (w : PAsymmWitness) : Bool :=
  let p := w.1
  let cf := w.2.1
  let qf := w.2.2.1
  let cg := w.2.2.2.1
  let qg := w.2.2.2.2
  let fL := polyToList inst.f
  let gL := polyToList inst.g
  let mf := qf.foldl (fun acc t ↦ acc + numRootsModList p t.1) 0
  let mg := qg.foldl (fun acc t ↦ acc + numRootsModList p t.1) 0
  let V := padicMult p inst.u₀.num.natAbs + padicMult p inst.u₀.den +
    padicMult p inst.t.num.natAbs + padicMult p inst.t.den
  let E := mf * mollEpsList fL + mg * mollEpsList gL
  let B := max (max (mollThresholdList fL) (mollThresholdList gL))
    ((4 * p * E + p * V + 2) * (4 * p * E + p * V + 2))
  decide (Nat.Prime p) &&
  decide (intModNat cf p ≠ 0) &&
  decide (intModNat cg p ≠ 0) &&
  decide (inst.u₀.num ≠ 0) &&
  decide (inst.t.num ≠ 0) &&
  decide (gL ≠ []) &&
  (List.range (polyListCauchyBound gL)).all
    (fun k ↦ decide (polyListEval gL ((k + 1 : ℕ) : ℤ) ≠ 0)) &&
  polyListEq fL (polyListMul [cf] (polyListProd (qf.map Prod.fst))) &&
  polyListEq gL (polyListMul [cg] (polyListProd (qg.map Prod.fst))) &&
  qf.all (bezoutCheck p) &&
  qg.all (bezoutCheck p) &&
  decide (mf ≠ mg) &&
  (List.range (B + 1)).all (fun n ↦ !(seqEqTarget inst n))

/-- `Primrec₂` refutation certificate for `p`-asymmetric recurrences. -/
noncomputable def pAsymmCert (inst : HypergeometricInput) (c : ℕ) : Bool :=
  match Encodable.decode (α := PAsymmWitness) c with
  | none => false
  | some w => pAsymmCheck inst w

private lemma primrec₂_pAsymmCheck : Primrec₂ pAsymmCheck := by
  change Primrec (fun x : HypergeometricInput × PAsymmWitness ↦ pAsymmCheck x.1 x.2)
  have hp : Primrec (fun x : HypergeometricInput × PAsymmWitness ↦ x.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hcf : Primrec (fun x : HypergeometricInput × PAsymmWitness ↦ x.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hqf : Primrec (fun x : HypergeometricInput × PAsymmWitness ↦ x.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hcg : Primrec (fun x : HypergeometricInput × PAsymmWitness ↦ x.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hqg : Primrec (fun x : HypergeometricInput × PAsymmWitness ↦ x.2.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hfL : Primrec (fun x : HypergeometricInput × PAsymmWitness ↦ polyToList x.1.f) :=
    primrec_input_fList.comp Primrec.fst
  have hgL : Primrec (fun x : HypergeometricInput × PAsymmWitness ↦ polyToList x.1.g) :=
    primrec_input_gList.comp Primrec.fst
  have hmf : Primrec (fun x : HypergeometricInput × PAsymmWitness ↦
      x.2.2.2.1.foldl (fun acc t ↦ acc + numRootsModList x.2.1 t.1) 0) :=
    Primrec.list_foldl hqf (Primrec.const 0)
      (Primrec.to₂ (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
        (primrec₂_numRootsModList.comp (hp.comp Primrec.fst)
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))))
  have hmg : Primrec (fun x : HypergeometricInput × PAsymmWitness ↦
      x.2.2.2.2.2.foldl (fun acc t ↦ acc + numRootsModList x.2.1 t.1) 0) :=
    Primrec.list_foldl hqg (Primrec.const 0)
      (Primrec.to₂ (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
        (primrec₂_numRootsModList.comp (hp.comp Primrec.fst)
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))))
  have hV : Primrec (fun x : HypergeometricInput × PAsymmWitness ↦
      padicMult x.2.1 x.1.u₀.num.natAbs + padicMult x.2.1 x.1.u₀.den +
        padicMult x.2.1 x.1.t.num.natAbs + padicMult x.2.1 x.1.t.den) :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp
          (primrec₂_padicMult.comp hp
            (primrec_int_natAbs.comp (primrec_input_u0Num.comp Primrec.fst)))
          (primrec₂_padicMult.comp hp (primrec_input_u0Den.comp Primrec.fst)))
        (primrec₂_padicMult.comp hp
          (primrec_int_natAbs.comp (primrec_input_tNum.comp Primrec.fst))))
      (primrec₂_padicMult.comp hp (primrec_input_tDen.comp Primrec.fst))
  have hE : Primrec (fun x : HypergeometricInput × PAsymmWitness ↦
      x.2.2.2.1.foldl (fun acc t ↦ acc + numRootsModList x.2.1 t.1) 0 *
        mollEpsList (polyToList x.1.f) +
      x.2.2.2.2.2.foldl (fun acc t ↦ acc + numRootsModList x.2.1 t.1) 0 *
        mollEpsList (polyToList x.1.g)) :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp hmf (primrec_mollEpsList.comp hfL))
      (Primrec.nat_mul.comp hmg (primrec_mollEpsList.comp hgL))
  have hS : Primrec (fun x : HypergeometricInput × PAsymmWitness ↦
      4 * x.2.1 * (x.2.2.2.1.foldl (fun acc t ↦ acc + numRootsModList x.2.1 t.1) 0 *
          mollEpsList (polyToList x.1.f) +
        x.2.2.2.2.2.foldl (fun acc t ↦ acc + numRootsModList x.2.1 t.1) 0 *
          mollEpsList (polyToList x.1.g)) +
      x.2.1 * (padicMult x.2.1 x.1.u₀.num.natAbs + padicMult x.2.1 x.1.u₀.den +
        padicMult x.2.1 x.1.t.num.natAbs + padicMult x.2.1 x.1.t.den) + 2) :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 4) hp) hE)
        (Primrec.nat_mul.comp hp hV))
      (Primrec.const 2)
  have hB : Primrec (fun x : HypergeometricInput × PAsymmWitness ↦
      max (max (mollThresholdList (polyToList x.1.f)) (mollThresholdList (polyToList x.1.g)))
        ((4 * x.2.1 * (x.2.2.2.1.foldl (fun acc t ↦ acc + numRootsModList x.2.1 t.1) 0 *
            mollEpsList (polyToList x.1.f) +
          x.2.2.2.2.2.foldl (fun acc t ↦ acc + numRootsModList x.2.1 t.1) 0 *
            mollEpsList (polyToList x.1.g)) +
        x.2.1 * (padicMult x.2.1 x.1.u₀.num.natAbs + padicMult x.2.1 x.1.u₀.den +
          padicMult x.2.1 x.1.t.num.natAbs + padicMult x.2.1 x.1.t.den) + 2) *
        (4 * x.2.1 * (x.2.2.2.1.foldl (fun acc t ↦ acc + numRootsModList x.2.1 t.1) 0 *
            mollEpsList (polyToList x.1.f) +
          x.2.2.2.2.2.foldl (fun acc t ↦ acc + numRootsModList x.2.1 t.1) 0 *
            mollEpsList (polyToList x.1.g)) +
        x.2.1 * (padicMult x.2.1 x.1.u₀.num.natAbs + padicMult x.2.1 x.1.u₀.den +
          padicMult x.2.1 x.1.t.num.natAbs + padicMult x.2.1 x.1.t.den) + 2))) :=
    Primrec.nat_max.comp
      (Primrec.nat_max.comp (primrec_mollThresholdList.comp hfL)
        (primrec_mollThresholdList.comp hgL))
      (Primrec.nat_mul.comp hS hS)
  have hc1 : Primrec (fun x : HypergeometricInput × PAsymmWitness ↦ decide (Nat.Prime x.2.1)) :=
    PrimrecPred.decide (primrecPred_nat_prime.comp hp)
  have hc2 : Primrec (fun x : HypergeometricInput × PAsymmWitness ↦
      decide (intModNat x.2.2.1 x.2.1 ≠ 0)) :=
    PrimrecPred.decide (PrimrecPred.not (Primrec.eq.comp (primrec₂_intModNat.comp hcf hp)
      (Primrec.const 0)))
  have hc3 : Primrec (fun x : HypergeometricInput × PAsymmWitness ↦
      decide (intModNat x.2.2.2.2.1 x.2.1 ≠ 0)) :=
    PrimrecPred.decide (PrimrecPred.not (Primrec.eq.comp (primrec₂_intModNat.comp hcg hp)
      (Primrec.const 0)))
  have hc4 : Primrec (fun x : HypergeometricInput × PAsymmWitness ↦ decide (x.1.u₀.num ≠ 0)) :=
    PrimrecPred.decide (PrimrecPred.not
      (Primrec.eq.comp (primrec_input_u0Num.comp Primrec.fst) (Primrec.const (0 : ℤ))))
  have hc5 : Primrec (fun x : HypergeometricInput × PAsymmWitness ↦ decide (x.1.t.num ≠ 0)) :=
    PrimrecPred.decide (PrimrecPred.not
      (Primrec.eq.comp (primrec_input_tNum.comp Primrec.fst) (Primrec.const (0 : ℤ))))
  have hc6 : Primrec (fun x : HypergeometricInput × PAsymmWitness ↦ decide (polyToList x.1.g ≠
    [])) :=
    PrimrecPred.decide (PrimrecPred.not (Primrec.eq.comp hgL (Primrec.const ([] : List ℤ))))
  have hc7 : Primrec (fun x : HypergeometricInput × PAsymmWitness ↦
      (List.range (polyListCauchyBound (polyToList x.1.g))).all
        (fun k ↦ decide (polyListEval (polyToList x.1.g) ((k + 1 : ℕ) : ℤ) ≠ 0))) := by
    have hR : PrimrecRel (fun (k : ℕ) (x : HypergeometricInput × PAsymmWitness) ↦
        polyListEval (polyToList x.1.g) ((k + 1 : ℕ) : ℤ) ≠ 0) :=
      PrimrecPred.not (Primrec.eq.comp
        (primrec₂_polyListEval.comp (hgL.comp Primrec.snd)
          (primrec_int_ofNat.comp (Primrec.succ.comp Primrec.fst)))
        (Primrec.const (0 : ℤ)))
    exact (PrimrecPred.decide ((PrimrecRel.forall_mem_list hR).comp
      (Primrec.list_range.comp (primrec_polyListCauchyBound.comp hgL)) Primrec.id)).of_eq
      fun x ↦ by apply Bool.eq_iff_iff.mpr; simp [List.all_eq_true]
  have hc8 : Primrec (fun x : HypergeometricInput × PAsymmWitness ↦
      polyListEq (polyToList x.1.f)
        (polyListMul [x.2.2.1] (polyListProd (x.2.2.2.1.map Prod.fst)))) :=
    primrec₂_polyListEq.comp hfL
      (primrec₂_polyListMul.comp
        (Primrec.list_cons.comp hcf (Primrec.const ([] : List ℤ)))
        (primrec_polyListProd.comp (Primrec.list_map hqf (Primrec.fst.comp Primrec.snd))))
  have hc9 : Primrec (fun x : HypergeometricInput × PAsymmWitness ↦
      polyListEq (polyToList x.1.g)
        (polyListMul [x.2.2.2.2.1] (polyListProd (x.2.2.2.2.2.map Prod.fst)))) :=
    primrec₂_polyListEq.comp hgL
      (primrec₂_polyListMul.comp
        (Primrec.list_cons.comp hcg (Primrec.const ([] : List ℤ)))
        (primrec_polyListProd.comp (Primrec.list_map hqg (Primrec.fst.comp Primrec.snd))))
  have hc10 : Primrec (fun x : HypergeometricInput × PAsymmWitness ↦
      x.2.2.2.1.all (bezoutCheck x.2.1)) := by
    have hR : PrimrecRel (fun (t : PAsymmFactor) (x : HypergeometricInput × PAsymmWitness) ↦
        bezoutCheck x.2.1 t = true) :=
      Primrec.eq.comp (primrec₂_bezoutCheck.comp (hp.comp Primrec.snd) Primrec.fst)
        (Primrec.const true)
    have hpred : PrimrecPred (fun x : HypergeometricInput × PAsymmWitness ↦
        x.2.2.2.1.all (bezoutCheck x.2.1) = true) :=
      ((PrimrecRel.forall_mem_list hR).comp hqf Primrec.id).of_eq
        (fun x ↦ by rw [List.all_eq_true]; rfl)
    exact (PrimrecPred.decide hpred).of_eq (fun x ↦ by simp)
  have hc11 : Primrec (fun x : HypergeometricInput × PAsymmWitness ↦
      x.2.2.2.2.2.all (bezoutCheck x.2.1)) := by
    have hR : PrimrecRel (fun (t : PAsymmFactor) (x : HypergeometricInput × PAsymmWitness) ↦
        bezoutCheck x.2.1 t = true) :=
      Primrec.eq.comp (primrec₂_bezoutCheck.comp (hp.comp Primrec.snd) Primrec.fst)
        (Primrec.const true)
    have hpred : PrimrecPred (fun x : HypergeometricInput × PAsymmWitness ↦
        x.2.2.2.2.2.all (bezoutCheck x.2.1) = true) :=
      ((PrimrecRel.forall_mem_list hR).comp hqg Primrec.id).of_eq
        (fun x ↦ by rw [List.all_eq_true]; rfl)
    exact (PrimrecPred.decide hpred).of_eq (fun x ↦ by simp)
  have hc12 : Primrec (fun x : HypergeometricInput × PAsymmWitness ↦
      decide (x.2.2.2.1.foldl (fun acc t ↦ acc + numRootsModList x.2.1 t.1) 0 ≠
        x.2.2.2.2.2.foldl (fun acc t ↦ acc + numRootsModList x.2.1 t.1) 0)) :=
    PrimrecPred.decide (PrimrecPred.not (Primrec.eq.comp hmf hmg))
  have hc13 : Primrec (fun x : HypergeometricInput × PAsymmWitness ↦
      (List.range (max (max (mollThresholdList (polyToList x.1.f))
            (mollThresholdList (polyToList x.1.g)))
          ((4 * x.2.1 * (x.2.2.2.1.foldl (fun acc t ↦ acc + numRootsModList x.2.1 t.1) 0 *
              mollEpsList (polyToList x.1.f) +
            x.2.2.2.2.2.foldl (fun acc t ↦ acc + numRootsModList x.2.1 t.1) 0 *
              mollEpsList (polyToList x.1.g)) +
          x.2.1 * (padicMult x.2.1 x.1.u₀.num.natAbs + padicMult x.2.1 x.1.u₀.den +
            padicMult x.2.1 x.1.t.num.natAbs + padicMult x.2.1 x.1.t.den) + 2) *
          (4 * x.2.1 * (x.2.2.2.1.foldl (fun acc t ↦ acc + numRootsModList x.2.1 t.1) 0 *
              mollEpsList (polyToList x.1.f) +
            x.2.2.2.2.2.foldl (fun acc t ↦ acc + numRootsModList x.2.1 t.1) 0 *
              mollEpsList (polyToList x.1.g)) +
          x.2.1 * (padicMult x.2.1 x.1.u₀.num.natAbs + padicMult x.2.1 x.1.u₀.den +
            padicMult x.2.1 x.1.t.num.natAbs + padicMult x.2.1 x.1.t.den) + 2)) + 1)).all
        (fun n ↦ !(seqEqTarget x.1 n))) := by
    have hR : PrimrecRel (fun (n : ℕ) (x : HypergeometricInput × PAsymmWitness) ↦
        seqEqTarget x.1 n = false) :=
      Primrec.eq.comp (primrec₂_seqEqTarget.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
        (Primrec.const false)
    exact (PrimrecPred.decide ((PrimrecRel.forall_mem_list hR).comp
      (Primrec.list_range.comp (Primrec.succ.comp hB)) Primrec.id)).of_eq
      fun x ↦ by apply Bool.eq_iff_iff.mpr; simp [List.all_eq_true]
  unfold pAsymmCheck
  exact primrec₂_bool_and.comp
    (primrec₂_bool_and.comp
      (primrec₂_bool_and.comp
        (primrec₂_bool_and.comp
          (primrec₂_bool_and.comp
            (primrec₂_bool_and.comp
              (primrec₂_bool_and.comp
                (primrec₂_bool_and.comp
                  (primrec₂_bool_and.comp
                    (primrec₂_bool_and.comp
                      (primrec₂_bool_and.comp
                        (primrec₂_bool_and.comp hc1 hc2) hc3) hc4) hc5) hc6) hc7) hc8) hc9)
            hc10) hc11) hc12) hc13

/-- `pAsymmCert` is primitive recursive. -/
theorem primrec₂_pAsymmCert : Primrec₂ pAsymmCert := by
  change Primrec (fun x : HypergeometricInput × ℕ ↦ pAsymmCert x.1 x.2)
  unfold pAsymmCert
  exact (Primrec.option_casesOn
    ((Primrec.decode (α := PAsymmWitness)).comp Primrec.snd)
    (Primrec.const false)
    (Primrec.to₂ (primrec₂_pAsymmCheck.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))).of_eq
    fun ⟨inst, c⟩ ↦ by cases Encodable.decode (α := PAsymmWitness) c <;> rfl

private lemma foldl_add_numRootsModList_eq_sum (p : ℕ) (qs : List PAsymmFactor) :
    qs.foldl (fun acc t ↦ acc + numRootsModList p t.1) 0 =
      (qs.map (fun t ↦ numRootsModList p t.1)).sum := by
  have haux : ∀ (l : List PAsymmFactor) (init : ℕ),
      l.foldl (fun acc t ↦ acc + numRootsModList p t.1) init =
        init + (l.map (fun t ↦ numRootsModList p t.1)).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a t ih =>
      intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
  simpa using haux qs 0

private lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have h1 : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_nat_mul]
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      norm_num; linarith
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have := Real.log_lt_log (Real.exp_pos (1 / 2 : ℝ)) h1
  rwa [Real.log_exp] at this

private lemma padicValInt_eq_padicMult {p : ℕ} (hp : p.Prime) {z : ℤ} (hz : z ≠ 0) :
    padicValInt p z = padicMult p z.natAbs := by
  have : Fact p.Prime := ⟨hp⟩
  rw [padicMult_eq_factorization hp (Int.natAbs_pos.mpr hz)]
  refine le_antisymm ?_ ?_
  · rw [← hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hz), ← Int.natCast_dvd]
    simpa using padicValInt_dvd z (p := p)
  · have hdvd : (p : ℤ) ^ (z.natAbs.factorization p) ∣ z := by
      rw [← Int.natCast_pow, Int.natCast_dvd]
      exact Nat.ordProj_dvd z.natAbs p
    exact ((padicValInt_dvd_iff _ z).mp hdvd).resolve_left hz

/-- Soundness of `pAsymmCert`: an accepted witness refutes `inst.HasTarget`. -/
theorem pAsymmCert_sound (inst : HypergeometricInput) (c : ℕ) (hv : inst.IsValid)
    (hcert : pAsymmCert inst c = true) : ¬ inst.HasTarget := by
  unfold pAsymmCert at hcert
  cases hdec : Encodable.decode (α := PAsymmWitness) c with
  | none => rw [hdec] at hcert; simp at hcert
  | some w =>
    rw [hdec] at hcert
    unfold pAsymmCheck at hcert
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at hcert
    rcases hcert with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hcf_mod⟩, hcg_mod⟩, hu0_num⟩, ht_num⟩, hg_nil⟩,
      hg_cauchy⟩, hf_eq⟩, hg_eq⟩, hf_bez⟩, hg_bez⟩, hmf_ne⟩, hno_hit⟩
    set p := w.1
    have : Fact p.Prime := ⟨hp⟩
    set cf := w.2.1
    set qf := w.2.2.1
    set cg := w.2.2.2.1
    set qg := w.2.2.2.2
    set mf := qf.foldl (fun acc t ↦ acc + numRootsModList p t.1) 0
    set mg := qg.foldl (fun acc t ↦ acc + numRootsModList p t.1) 0
    set V := padicMult p inst.u₀.num.natAbs + padicMult p inst.u₀.den +
      padicMult p inst.t.num.natAbs + padicMult p inst.t.den
    set E := mf * mollEpsList (polyToList inst.f) + mg * mollEpsList (polyToList inst.g)
    set B := max (max (mollThresholdList (polyToList inst.f))
      (mollThresholdList (polyToList inst.g)))
      ((4 * p * E + p * V + 2) * (4 * p * E + p * V + 2))
    have hcf_ndvd : ¬ (p : ℤ) ∣ cf := fun hd ↦ hcf_mod ((intModNat_eq_zero_iff hp.pos).mpr hd)
    have hcg_ndvd : ¬ (p : ℤ) ∣ cg := fun hd ↦ hcg_mod ((intModNat_eq_zero_iff hp.pos).mpr hd)
    have hg_ne0 : inst.g ≠ 0 := fun h0 ↦ hg_nil (by simp [h0])
    have hg_nz : ∀ k : ℕ, 1 ≤ k → inst.g.eval (k : ℤ) ≠ 0 := by
      intro k hk1 h0
      have hle := natAbs_le_polyListCauchyBound_of_eval_eq_zero hg_ne0 h0
      simp only [Int.natAbs_natCast] at hle
      have hk_lt : k - 1 < polyListCauchyBound (polyToList inst.g) := by omega
      have hne := hg_cauchy (k - 1) (List.mem_range.mpr hk_lt)
      rw [polyListEval_polyToList, show k - 1 + 1 = k by omega] at hne
      exact hne h0
    have hf_fac : inst.f = C cf * (qf.map (fun t ↦ listToPoly t.1)).prod := by
      have h1 := (polyListEq_eq_true_iff _ _).mp hf_eq
      rw [listToPoly_polyToList, listToPoly_polyListMul, listToPoly_polyListProd,
        List.map_map] at h1
      simpa [Function.comp_def] using h1
    have hg_fac : inst.g = C cg * (qg.map (fun t ↦ listToPoly t.1)).prod := by
      have h1 := (polyListEq_eq_true_iff _ _).mp hg_eq
      rw [listToPoly_polyToList, listToPoly_polyListMul, listToPoly_polyListProd,
        List.map_map] at h1
      simpa [Function.comp_def] using h1
    have hf_sep : ∀ q ∈ qf.map (fun t ↦ listToPoly t.1),
        (q.map (Int.castRingHom (ZMod p))).Separable := by
      intro q hq
      rcases List.mem_map.mp hq with ⟨t, ht, rfl⟩
      exact separable_of_bezoutCheck hp (hf_bez t ht)
    have hg_sep : ∀ q ∈ qg.map (fun t ↦ listToPoly t.1),
        (q.map (Int.castRingHom (ZMod p))).Separable := by
      intro q hq
      rcases List.mem_map.mp hq with ⟨t, ht, rfl⟩
      exact separable_of_bezoutCheck hp (hg_bez t ht)
    have hmf_eq : mf = numRootsMod inst.f p := by
      rw [hf_fac, numRootsMod_C_mul_list_prod' hcf_ndvd hf_sep, List.map_map]
      simp only [mf, foldl_add_numRootsModList_eq_sum]
      congr 1
      refine List.map_congr_left fun t ht ↦ ?_
      exact numRootsModList_eq_numRootsMod hp (separable_of_bezoutCheck hp (hf_bez t ht))
    have hmg_eq : mg = numRootsMod inst.g p := by
      rw [hg_fac, numRootsMod_C_mul_list_prod' hcg_ndvd hg_sep, List.map_map]
      simp only [mg, foldl_add_numRootsModList_eq_sum]
      congr 1
      refine List.map_congr_left fun t ht ↦ ?_
      exact numRootsModList_eq_numRootsMod hp (separable_of_bezoutCheck hp (hg_bez t ht))
    intro htar
    rcases (HypergeometricInput.hasTarget_iff inst).mp htar with ⟨n, hn_eq⟩
    by_cases hnB : n ≤ B
    · have hfalse := hno_hit n (List.mem_range.mpr (by omega))
      have htrue := (seqEqTarget_eq_true_iff hv n).mpr hn_eq
      rw [htrue] at hfalse; exact Bool.noConfusion hfalse
    · push Not at hnB
      have hnf : mollThreshold inst.f < n :=
        lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hnB
      have hng : mollThreshold inst.g < n :=
        lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hnB
      have hbf := moll_valuation_bounds_of_separable_factors hp hf_fac hcf_ndvd hf_sep
        (fun k _ ↦ hv.eval_ne_zero k) hnf
      have hbg := moll_valuation_bounds_of_separable_factors hp hg_fac hcg_ndvd hg_sep hg_nz hng
      -- Compare exact `p`-adic valuation of `seqNum inst n * t.den = t.num * seqDen inst n`.
      have hcross : seqNum inst n * (inst.t.den : ℤ) = inst.t.num * seqDen inst n := by
        have hq : (seqNum inst n : ℚ) / (seqDen inst n : ℚ) =
            (inst.t.num : ℚ) / (inst.t.den : ℚ) := by
          rw [← seq_eq_seqNum_div_seqDen, hn_eq, Rat.num_div_den]
        have hd1 : (seqDen inst n : ℚ) ≠ 0 := by exact_mod_cast seqDen_ne_zero hv n
        have hd2 : (inst.t.den : ℚ) ≠ 0 := by exact_mod_cast inst.t.den_nz
        rw [div_eq_div_iff hd1 hd2] at hq
        exact_mod_cast hq
      rw [seqNum_eq, seqDen_eq] at hcross
      have hmg_ne0 : monicSeq inst.g n ≠ 0 := by
        rw [monicSeq_eq_prod]
        exact Finset.prod_ne_zero_iff.mpr fun k hk ↦ hg_nz k (Finset.mem_Icc.mp hk).1
      have hmf_ne0 : monicSeq inst.f n ≠ 0 := monicSeq_ne_zero hv.eval_ne_zero n
      have hval_eq : padicValInt p inst.u₀.num + padicValInt p (monicSeq inst.g n) +
          padicValInt p (inst.t.den : ℤ) =
          padicValInt p inst.t.num + padicValInt p (inst.u₀.den : ℤ) +
          padicValInt p (monicSeq inst.f n) := by
        have hv1 := congr_arg (padicValInt p) hcross
        have htd : (inst.t.den : ℤ) ≠ 0 := by exact_mod_cast inst.t.den_nz
        have hud : (inst.u₀.den : ℤ) ≠ 0 := by exact_mod_cast inst.u₀.den_nz
        rw [padicValInt.mul (mul_ne_zero hu0_num hmg_ne0) htd,
          padicValInt.mul hu0_num hmg_ne0,
          padicValInt.mul ht_num (mul_ne_zero hud hmf_ne0),
          padicValInt.mul hud hmf_ne0] at hv1
        omega
      have hV_eq : V = padicValInt p inst.u₀.num + padicValInt p (inst.u₀.den : ℤ) +
          padicValInt p inst.t.num + padicValInt p (inst.t.den : ℤ) := by
        have htd : (inst.t.den : ℤ) ≠ 0 := by exact_mod_cast inst.t.den_nz
        have hud : (inst.u₀.den : ℤ) ≠ 0 := by exact_mod_cast inst.u₀.den_nz
        rw [padicValInt_eq_padicMult hp hu0_num, padicValInt_eq_padicMult hp hud,
          padicValInt_eq_padicMult hp ht_num, padicValInt_eq_padicMult hp htd]
        simp [V]
      have hdiff_le_V :
          |(padicValInt p (monicSeq inst.g n) : ℝ) - (padicValInt p (monicSeq inst.f n) : ℝ)| ≤
            (V : ℝ) := by
        have hle1 : (padicValInt p (monicSeq inst.g n) : ℝ) ≤
            (padicValInt p (monicSeq inst.f n) : ℝ) + (V : ℝ) := by
          exact_mod_cast (by omega : padicValInt p (monicSeq inst.g n) ≤
            padicValInt p (monicSeq inst.f n) + V)
        have hle2 : (padicValInt p (monicSeq inst.f n) : ℝ) ≤
            (padicValInt p (monicSeq inst.g n) : ℝ) + (V : ℝ) := by
          exact_mod_cast (by omega : padicValInt p (monicSeq inst.f n) ≤
            padicValInt p (monicSeq inst.g n) + V)
        rw [abs_le]
        constructor <;> linarith
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        linarith
      have hlogp_gt : (1 / 2 : ℝ) < Real.log (p : ℝ) :=
        lt_of_lt_of_le log_two_gt_half (Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le))
      have hn_sq : (4 * p * E + p * V + 2) * (4 * p * E + p * V + 2) < n :=
        lt_of_le_of_lt (le_max_right _ _) hnB
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        have : 0 < n := by omega
        exact_mod_cast this
      have hsqrt_gt : ((4 * p * E + p * V + 2 : ℕ) : ℝ) < Real.sqrt (n : ℝ) := by
        have hsq : (((4 * p * E + p * V + 2 : ℕ) : ℝ)) ^ 2 < (n : ℝ) := by
          rw [sq]; exact_mod_cast hn_sq
        have h1 := Real.sqrt_lt_sqrt (by positivity) hsq
        rwa [Real.sqrt_sq (Nat.cast_nonneg _)] at h1
      have hlogn_le : Real.log (n : ℝ) / Real.log (p : ℝ) ≤ 4 * Real.sqrt (n : ℝ) := by
        have h1 : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
          have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn_pos)
          rw [Real.log_sqrt hn_pos.le] at this; linarith
        rw [div_le_iff₀ (by linarith)]
        nlinarith [Real.sqrt_nonneg (n : ℝ)]
      have hE_eq : (E : ℝ) =
          (numRootsMod inst.f p : ℝ) * (mollEps inst.f : ℝ) +
            (numRootsMod inst.g p : ℝ) * (mollEps inst.g : ℝ) := by
        have hE_nat : E = numRootsMod inst.f p * mollEps inst.f +
            numRootsMod inst.g p * mollEps inst.g := by
          rw [← hmf_eq, ← hmg_eq]
        rw [hE_nat]; push_cast; rfl
      have hmain_lb : (n : ℝ) / (p : ℝ) - 4 * (E : ℝ) * Real.sqrt (n : ℝ) ≤
          |(padicValInt p (monicSeq inst.g n) : ℝ) - (padicValInt p (monicSeq inst.f n) : ℝ)| := by
        have hnp_le : (n : ℝ) / (p : ℝ) ≤ (n : ℝ) / ((p : ℝ) - 1) :=
          div_le_div_of_nonneg_left hn_pos.le hp1_pos (by linarith)
        have herr_le : ((numRootsMod inst.f p : ℝ) * (mollEps inst.f : ℝ) +
            (numRootsMod inst.g p : ℝ) * (mollEps inst.g : ℝ)) *
              (Real.log (n : ℝ) / Real.log (p : ℝ)) ≤ 4 * (E : ℝ) * Real.sqrt (n : ℝ) := by
          rw [← hE_eq]
          have := mul_le_mul_of_nonneg_left hlogn_le (Nat.cast_nonneg (α := ℝ) E)
          linarith
        rcases lt_or_gt_of_ne (show numRootsMod inst.f p ≠ numRootsMod inst.g p by
          rwa [← hmf_eq, ← hmg_eq]) with hlt | hgt
        · have hge1 : (1 : ℝ) ≤ (numRootsMod inst.g p : ℝ) - (numRootsMod inst.f p : ℝ) := by
            have : numRootsMod inst.f p + 1 ≤ numRootsMod inst.g p := hlt
            have : (numRootsMod inst.f p : ℝ) + 1 ≤ (numRootsMod inst.g p : ℝ) := by
              exact_mod_cast this
            linarith
          have h1 : ((numRootsMod inst.g p : ℝ) - (numRootsMod inst.f p : ℝ)) *
              ((n : ℝ) / ((p : ℝ) - 1)) -
              ((numRootsMod inst.f p : ℝ) * (mollEps inst.f : ℝ) +
                (numRootsMod inst.g p : ℝ) * (mollEps inst.g : ℝ)) *
                (Real.log (n : ℝ) / Real.log (p : ℝ)) ≤
              (padicValInt p (monicSeq inst.g n) : ℝ) -
                (padicValInt p (monicSeq inst.f n) : ℝ) := by
            have hf2 := hbf.2; have hg1 := hbg.1
            have hr1 : (numRootsMod inst.f p : ℝ) *
                ((n : ℝ) / ((p : ℝ) - 1) + (mollEps inst.f : ℝ) * Real.log n / Real.log p) =
                (numRootsMod inst.f p : ℝ) * ((n : ℝ) / ((p : ℝ) - 1)) +
                  (numRootsMod inst.f p : ℝ) * (mollEps inst.f : ℝ) *
                    (Real.log n / Real.log p) := by ring
            have hr2 : (numRootsMod inst.g p : ℝ) *
                ((n : ℝ) / ((p : ℝ) - 1) - (mollEps inst.g : ℝ) * Real.log n / Real.log p) =
                (numRootsMod inst.g p : ℝ) * ((n : ℝ) / ((p : ℝ) - 1)) -
                  (numRootsMod inst.g p : ℝ) * (mollEps inst.g : ℝ) *
                    (Real.log n / Real.log p) := by ring
            linarith
          have h2 : (n : ℝ) / ((p : ℝ) - 1) ≤
              ((numRootsMod inst.g p : ℝ) - (numRootsMod inst.f p : ℝ)) *
                ((n : ℝ) / ((p : ℝ) - 1)) :=
            le_mul_of_one_le_left (div_nonneg hn_pos.le hp1_pos.le) hge1
          have h3 := le_abs_self ((padicValInt p (monicSeq inst.g n) : ℝ) -
            (padicValInt p (monicSeq inst.f n) : ℝ))
          linarith
        · have hge1 : (1 : ℝ) ≤ (numRootsMod inst.f p : ℝ) - (numRootsMod inst.g p : ℝ) := by
            have : numRootsMod inst.g p + 1 ≤ numRootsMod inst.f p := hgt
            have : (numRootsMod inst.g p : ℝ) + 1 ≤ (numRootsMod inst.f p : ℝ) := by
              exact_mod_cast this
            linarith
          have h1 : ((numRootsMod inst.f p : ℝ) - (numRootsMod inst.g p : ℝ)) *
              ((n : ℝ) / ((p : ℝ) - 1)) -
              ((numRootsMod inst.f p : ℝ) * (mollEps inst.f : ℝ) +
                (numRootsMod inst.g p : ℝ) * (mollEps inst.g : ℝ)) *
                (Real.log (n : ℝ) / Real.log (p : ℝ)) ≤
              (padicValInt p (monicSeq inst.f n) : ℝ) -
                (padicValInt p (monicSeq inst.g n) : ℝ) := by
            have hf1 := hbf.1; have hg2 := hbg.2
            have hr1 : (numRootsMod inst.f p : ℝ) *
                ((n : ℝ) / ((p : ℝ) - 1) - (mollEps inst.f : ℝ) * Real.log n / Real.log p) =
                (numRootsMod inst.f p : ℝ) * ((n : ℝ) / ((p : ℝ) - 1)) -
                  (numRootsMod inst.f p : ℝ) * (mollEps inst.f : ℝ) *
                    (Real.log n / Real.log p) := by ring
            have hr2 : (numRootsMod inst.g p : ℝ) *
                ((n : ℝ) / ((p : ℝ) - 1) + (mollEps inst.g : ℝ) * Real.log n / Real.log p) =
                (numRootsMod inst.g p : ℝ) * ((n : ℝ) / ((p : ℝ) - 1)) +
                  (numRootsMod inst.g p : ℝ) * (mollEps inst.g : ℝ) *
                    (Real.log n / Real.log p) := by ring
            linarith
          have h2 : (n : ℝ) / ((p : ℝ) - 1) ≤
              ((numRootsMod inst.f p : ℝ) - (numRootsMod inst.g p : ℝ)) *
                ((n : ℝ) / ((p : ℝ) - 1)) :=
            le_mul_of_one_le_left (div_nonneg hn_pos.le hp1_pos.le) hge1
          have h3 := neg_le_abs ((padicValInt p (monicSeq inst.g n) : ℝ) -
            (padicValInt p (monicSeq inst.f n) : ℝ))
          linarith
      have hcontra : (V : ℝ) < (n : ℝ) / (p : ℝ) - 4 * (E : ℝ) * Real.sqrt (n : ℝ) := by
        rw [lt_sub_iff_add_lt, lt_div_iff₀ hp_pos]
        have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        push_cast at hsqrt_gt
        have hp_nn : (0 : ℝ) ≤ (p : ℝ) := hp_pos.le
        have hE_nn : (0 : ℝ) ≤ (E : ℝ) := Nat.cast_nonneg E
        have hV_nn : (0 : ℝ) ≤ (V : ℝ) := Nat.cast_nonneg V
        have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by nlinarith
        have h2 : (4 * (p : ℝ) * (E : ℝ) + (p : ℝ) * (V : ℝ) + 2) * Real.sqrt (n : ℝ) <
            Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
          mul_lt_mul_of_pos_right hsqrt_gt (by linarith)
        have h3 : (V : ℝ) * (p : ℝ) ≤ (p : ℝ) * (V : ℝ) * Real.sqrt (n : ℝ) := by
          rw [mul_comm (V : ℝ) (p : ℝ)]
          exact le_mul_of_one_le_right (mul_nonneg hp_nn hV_nn) h1
        have h4 : (0 : ℝ) < 2 * Real.sqrt (n : ℝ) := by linarith
        linarith
      linarith

private lemma exists_bezout_factor_witness {f : ℤ[X]} {p : ℕ} (hf_ne : f ≠ 0)
    (hp_hensel : IsHenselPrime f p) :
    ∃ (c : ℤ) (qf : List PAsymmFactor),
      intModNat c p ≠ 0 ∧
      polyListEq (polyToList f) (polyListMul [c] (polyListProd (qf.map Prod.fst))) = true ∧
      qf.all (bezoutCheck p) = true := by
  rcases (isHenselPrime_iff f p).mp hp_hensel with ⟨hp, hfnz_mod, hdiscr⟩
  have : Fact p.Prime := ⟨hp⟩
  set F : Multiset ℤ[X] := UniqueFactorizationMonoid.factors f
  have hassoc : Associated F.prod f := UniqueFactorizationMonoid.factors_prod hf_ne
  rcases hassoc with ⟨u, hu⟩
  obtain ⟨c, hc_unit, hcu⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hfac : f = C c * F.toList.prod := by
    rw [← hu, ← hcu, Multiset.prod_toList, mul_comm]
  have hc_ndvd : ¬ (p : ℤ) ∣ c := by
    intro hd
    have hp_unit : IsUnit (p : ℤ) := isUnit_of_dvd_unit hd hc_unit
    have h1 : (p : ℤ).natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp hp_unit
    have : p = 1 := by simpa using h1
    exact hp.ne_one this
  have hlift : ∀ P : (ZMod p)[X], ∃ Q : ℤ[X], Q.map (Int.castRingHom (ZMod p)) = P := fun P ↦ by
    refine ⟨∑ i ∈ P.support, C ((P.coeff i).val : ℤ) * X ^ i, ?_⟩
    rw [Polynomial.map_sum]
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Int.coe_castRingHom, Int.cast_natCast, ZMod.natCast_zmod_val]
    exact (Polynomial.as_sum_support_C_mul_X_pow P).symm
  have hmk : ∀ q ∈ F.toList, ∃ t : PAsymmFactor, t.1 = polyToList q ∧ bezoutCheck p t = true := by
    intro q hq
    have hq_mem : q ∈ F := Multiset.mem_toList.mp hq
    have hq_irr : Irreducible q := UniqueFactorizationMonoid.irreducible_of_factor q hq_mem
    have hq_dvd : q ∣ f := by rw [hfac]; exact dvd_mul_of_dvd_right (List.dvd_prod hq) _
    have hq_mod : q.map (Int.castRingHom (ZMod p)) ≠ 0 := by
      intro h0; rcases hq_dvd with ⟨r, hr⟩
      apply hfnz_mod; rw [hr, Polynomial.map_mul, h0, zero_mul]
    have hsep := separable_map_zmod_of_not_dvd_discr hp hq_mod (hdiscr q hq_irr hq_dvd)
    rcases hsep with ⟨abar, bbar, hab⟩
    obtain ⟨a, ha⟩ := hlift abar
    obtain ⟨b, hb⟩ := hlift bbar
    refine ⟨(polyToList q, polyToList a, polyToList b), rfl, ?_⟩
    rw [bezoutCheck, polyListEqMod_eq_true_iff hp.pos, listToPoly_polyListAdd,
      listToPoly_polyListMul, listToPoly_polyListMul, listToPoly_polyListDeriv,
      listToPoly_polyToList, listToPoly_polyToList, listToPoly_polyToList,
      Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← Polynomial.derivative_map,
      ha, hb, hab]
    simp
  have hex_list : ∀ l : List ℤ[X],
      (∀ q ∈ l, ∃ t : PAsymmFactor, t.1 = polyToList q ∧ bezoutCheck p t = true) →
      ∃ ts : List PAsymmFactor,
        ts.map (fun t ↦ listToPoly t.1) = l ∧ ts.all (bezoutCheck p) = true := by
    intro l
    induction l with
    | nil => intro _; exact ⟨[], rfl, rfl⟩
    | cons a t ih =>
      intro hall
      obtain ⟨ta, hta1, hta2⟩ := hall a (by simp)
      obtain ⟨ts, hts1, hts2⟩ := ih fun q hq ↦ hall q (by simp [hq])
      refine ⟨ta :: ts, ?_, by simp [hta2, hts2]⟩
      simp [hta1, listToPoly_polyToList, hts1]
  obtain ⟨qf, hqf_map, hqf_bez⟩ := hex_list F.toList hmk
  refine ⟨c, qf, fun h0 ↦ hc_ndvd ((intModNat_eq_zero_iff hp.pos).mp h0), ?_, hqf_bez⟩
  rw [polyListEq_eq_true_iff, listToPoly_polyToList, listToPoly_polyListMul,
    listToPoly_polyListProd, List.map_map]
  have h1 : listToPoly [c] = C c := by simp
  rw [h1, hfac]
  congr 1
  change F.toList.prod = (qf.map fun x ↦ listToPoly x.1).prod
  rw [hqf_map]

/-- Completeness of `pAsymmCert` on valid quasi-standard `p`-asymmetric refutations. -/
theorem pAsymmCert_complete {inst : HypergeometricInput} {p : ℕ}
    (hv : inst.IsValid) (hqs : inst.IsQuasiStandard)
    (hasym : IsPAsymmetric inst.f inst.g p) (hno : ¬ inst.HasTarget) :
    ∃ c : ℕ, pAsymmCert inst c = true := by
  rcases (HypergeometricInput.isQuasiStandard_iff inst).mp hqs with ⟨hu0, ht0, hg_nz, _, _⟩
  rcases (isPAsymmetric_iff inst.f inst.g p).mp hasym with ⟨hfg_hensel, hnum_ne⟩
  have hp : p.Prime := ((isHenselPrime_iff _ p).mp hfg_hensel).1
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hf_hensel, hg_hensel⟩ := isHenselPrime_mul_iff hp hfg_hensel
  have hf_ne0 : inst.f ≠ 0 := fun h0 ↦ hv.eval_ne_zero 0 (by simp [h0])
  have hg_ne0 : inst.g ≠ 0 := fun h0 ↦ hg_nz 1 Nat.one_pos (by simp [h0])
  obtain ⟨cf, qf, hcf_mod, hf_eq, hf_bez⟩ := exists_bezout_factor_witness hf_ne0 hf_hensel
  obtain ⟨cg, qg, hcg_mod, hg_eq, hg_bez⟩ := exists_bezout_factor_witness hg_ne0 hg_hensel
  set w : PAsymmWitness := (p, cf, qf, cg, qg)
  refine ⟨Encodable.encode w, ?_⟩
  unfold pAsymmCert
  rw [Encodable.encodek]
  unfold pAsymmCheck
  simp only [w, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true']
  have hcf_ndvd : ¬ (p : ℤ) ∣ cf := fun hd ↦ hcf_mod ((intModNat_eq_zero_iff hp.pos).mpr hd)
  have hcg_ndvd : ¬ (p : ℤ) ∣ cg := fun hd ↦ hcg_mod ((intModNat_eq_zero_iff hp.pos).mpr hd)
  have hf_fac : inst.f = C cf * (qf.map (fun t ↦ listToPoly t.1)).prod := by
    have h1 := (polyListEq_eq_true_iff _ _).mp hf_eq
    rw [listToPoly_polyToList, listToPoly_polyListMul, listToPoly_polyListProd, List.map_map] at h1
    simpa [Function.comp_def] using h1
  have hg_fac : inst.g = C cg * (qg.map (fun t ↦ listToPoly t.1)).prod := by
    have h1 := (polyListEq_eq_true_iff _ _).mp hg_eq
    rw [listToPoly_polyToList, listToPoly_polyListMul, listToPoly_polyListProd, List.map_map] at h1
    simpa [Function.comp_def] using h1
  have hf_bez' : ∀ t ∈ qf, bezoutCheck p t = true := List.all_eq_true.mp hf_bez
  have hg_bez' : ∀ t ∈ qg, bezoutCheck p t = true := List.all_eq_true.mp hg_bez
  have hmf_eq : qf.foldl (fun acc t ↦ acc + numRootsModList p t.1) 0 = numRootsMod inst.f p := by
    rw [hf_fac, numRootsMod_C_mul_list_prod' hcf_ndvd (fun q hq ↦ by
        rcases List.mem_map.mp hq with ⟨t, ht, rfl⟩
        exact separable_of_bezoutCheck hp (hf_bez' t ht)),
      List.map_map, foldl_add_numRootsModList_eq_sum]
    congr 1
    exact List.map_congr_left fun t ht ↦
      numRootsModList_eq_numRootsMod hp (separable_of_bezoutCheck hp (hf_bez' t ht))
  have hmg_eq : qg.foldl (fun acc t ↦ acc + numRootsModList p t.1) 0 = numRootsMod inst.g p := by
    rw [hg_fac, numRootsMod_C_mul_list_prod' hcg_ndvd (fun q hq ↦ by
        rcases List.mem_map.mp hq with ⟨t, ht, rfl⟩
        exact separable_of_bezoutCheck hp (hg_bez' t ht)),
      List.map_map, foldl_add_numRootsModList_eq_sum]
    congr 1
    exact List.map_congr_left fun t ht ↦
      numRootsModList_eq_numRootsMod hp (separable_of_bezoutCheck hp (hg_bez' t ht))
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hcf_mod⟩, hcg_mod⟩, fun h ↦ hu0 (Rat.num_eq_zero.mp h)⟩,
    fun h ↦ ht0 (Rat.num_eq_zero.mp h)⟩,
    fun h ↦ hg_ne0 (by have := congr_arg listToPoly h; simpa [listToPoly_polyToList] using this)⟩,
    fun k _ ↦ by rw [polyListEval_polyToList]; exact hg_nz (k + 1) (Nat.succ_pos k)⟩,
    hf_eq⟩, hg_eq⟩, hf_bez'⟩, hg_bez'⟩, by rwa [hmf_eq, hmg_eq]⟩,
    fun n _ ↦ Bool.eq_false_iff.mpr fun htrue ↦
      hno ((HypergeometricInput.hasTarget_iff inst).mpr
        ⟨n, (seqEqTarget_eq_true_iff hv n).mp htrue⟩)⟩

/-- **Lemma 9 (`lem-p-assym`, `main.tex:620-624`)**: there is a partial-recursive procedure to
decide the Membership Problem for valid hypergeometric sequences whose defining recurrence is
`p`-asymmetric for some prime `p`. -/
theorem lem_p_assym :
    IsDecidableOn
      (fun inst : HypergeometricInput ↦ inst.IsValid ∧ ∃ p : ℕ, IsPAsymmetric inst.f inst.g p)
      HypergeometricInput.HasTarget := by
  let cert : HypergeometricInput → ℕ → Bool := fun inst c ↦ nonStdCert inst c || pAsymmCert inst c
  refine isDecidableOn_of_refutation_certificate cert
    (primrec₂_bool_or.comp primrec₂_nonStdCert primrec₂_pAsymmCert) ?_ ?_
  · intro inst c hv hc
    rcases Bool.or_eq_true_iff.mp hc with h1 | h2
    · exact nonStdCert_sound inst c hv h1
    · exact pAsymmCert_sound inst c hv h2
  · intro inst hv ⟨p, hasym⟩ hno
    by_cases hqs : inst.IsQuasiStandard
    · obtain ⟨c, hc⟩ := pAsymmCert_complete hv hqs hasym hno
      exact ⟨c, by simp [cert, hc]⟩
    · obtain ⟨c, hc⟩ := nonStdCert_complete inst hv hno hqs
      exact ⟨c, by simp [cert, hc]⟩


end

end Papers.arxiv_2303_09204
