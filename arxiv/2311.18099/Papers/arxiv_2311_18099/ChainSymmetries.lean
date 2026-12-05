module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Hamaker, "Dual Schubert polynomials
   via a Cauchy identity", arXiv:2311.18099, https://arxiv.org/abs/2311.18099. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18099.DualSchubert
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Chain Symmetries, Skew Expansion, and Multiplicity-Weighted Repair

This module formalizes the symmetry and skew-adjointness consequences of the Cauchy identity and
iterated Monk expansion for `arXiv:2311.18099` (*Dual Schubert polynomials via a Cauchy
identity*), together with the Case-1 counterexample and sharp repair for unlabeled chain symmetry:

1. **Label-permutation invariance** (`DualSchubNote.tex:369–376`): `labeledChainCount_perm` and
   `card_labeledChain_perm` show $|\mathcal{C}_{\mathbf{d}}(u, w)| =
   |\mathcal{C}_{\mathbf{d}'}(u, w)|$ whenever $\mathbf{d}' \sim \mathbf{d}$.
2. **Skew adjointness and skew expansion** (`DualSchubNote.tex:310–319`):
   `pderiv_zero_skewDualSchubert`, `pderiv_succ_skewDualSchubert`,
   `fischerBilin_mul_schubertPoly_skewDualSchubert`,
   `fischerBilin_schubertPoly_skewDualSchubert`,
   and `skewDualSchubert_eq_sum_lrCoeff`
   ($\mathfrak{D}_{u,w} = \sum_v c_{uv}^w \mathfrak{D}_{1,v}$).
3. **Labeled chain symmetry** (`\label{c:chain-symmetry}`, `DualSchubNote.tex:321–327`):
   `labeledChainCount_eq_sum_lrCoeff` and `card_labeledChain_eq_sum_lrCoeff`.
4. **Unlabeled chain counterexample and sharp repair** (`DualSchubNote.tex:325`):
   `unlabeled_chain_symmetry_counterexample` exhibits $u = s_0$, $w = s_1 s_0$ where
   $|\mathcal{C}(u,w)| = 1 \neq 2 = \sum_v c_{uv}^w |\mathcal{C}(1,v)|$, while
   `sum_labelMult_bruhatChain_eq_sum_lrCoeff` proves the sharp edge-multiplicity identity
   $\sum_{C \in \mathcal{C}(u,w)} \prod (b_i - a_i) = \sum_v c_{uv}^w \sum_{C \in \mathcal{C}(1,v)}
   \prod (b_i - a_i)$.

## Main declarations

* `labeledChainCount_perm`, `card_labeledChain_perm`.
* `fischerBilin_X_mul_left`, `pderiv_zero_skewDualSchubert`, `pderiv_succ_skewDualSchubert`,
  `fischerBilin_mul_schubertPoly_skewDualSchubert`, `fischerBilin_schubertPoly_mul_dualSchubert`,
  `fischerBilin_schubertPoly_skewDualSchubert`, `eq_of_forall_fischerBilin_schubertPoly_eq`,
  `skewDualSchubert_eq_sum_lrCoeff`, `skewDualSchubert_eq_sum_lrCoeff_dualSchubert`.
* `labeledChainCount_eq_sum_lrCoeff`, `card_labeledChain_eq_sum_lrCoeff`.
* `coverMultiplicity`, `coverMultiplicity_eq`, `BruhatChain.labelMult`,
  `sum_labelMult_bruhatChain_eq_sum_lrCoeff`, `unlabeled_chain_symmetry_counterexample`.

## Source correspondence

* `DualSchubNote.tex` (`arXiv:2311.18099`):
  * Section 2.3 (`\label{eq:skew}`, skew adjointness)
  * Section 3 (unnumbered permutation-invariance corollary)

## Formalization Notes

* `\label{c:chain-symmetry}` (`DualSchubNote.tex:325`): the second equality
  $|\mathcal{C}(u,w)| = \sum_v c_{uv}^w |\mathcal{C}(1,v)|$ fails because a Bruhat cover
  $v_{i-1} \to v_i$ with $v_i = v_{i-1}(a_i, b_i)$ admits $b_i - a_i$ labels, not $1$.
  At $u = s_0$, $w = s_1 s_0$, $|\mathcal{C}(s_0, s_1 s_0)| = 1$ while
  $\sum_v c_{s_0,v}^{s_1 s_0} |\mathcal{C}(1,v)| = 2$ (`unlabeled_chain_symmetry_counterexample`).
  Weighting each chain by $\prod_i (b_i - a_i)$ restores the exact identity
  (`sum_labelMult_bruhatChain_eq_sum_lrCoeff`).
-/

public section

namespace Papers.arxiv_2311_18099

open Combinatorics.DoubleSchubert

section LabelPermutationInvariance

/-- Label-permutation invariance (`DualSchubNote.tex:369–376`): if `d'` is a permutation of `d`,
then `labeledChainCount d u w = labeledChainCount d' u w`. -/
theorem labeledChainCount_perm {d d' : List ℕ} (h : d.Perm d') (u w : SymmInf) :
    labeledChainCount d u w = labeledChainCount d' u w := by
  classical
  have hprod : (d.map fun r ↦ schubertPoly ℤ (simpleReflection r)).prod * schubertPoly ℤ u =
      (d'.map fun r ↦ schubertPoly ℤ (simpleReflection r)).prod * schubertPoly ℤ u := by
    rw [(h.map fun r ↦ schubertPoly ℤ (simpleReflection r)).prod_eq]
  rw [iterated_monk_formula, iterated_monk_formula] at hprod
  have hcoeff := congrArg (fun p ↦ (schubertPolyBasis ℤ).repr p w) hprod
  have heval : ∀ (l : List ℕ),
      (schubertPolyBasis ℤ).repr
        (∑ z ∈ (finite_support_labeledChainCount l u).toFinset,
          (labeledChainCount l u z : MvPolynomial ℕ ℤ) * schubertPoly ℤ z) w =
      (labeledChainCount l u w : ℤ) := fun l ↦ by
    have hrewrite :
        (∑ z ∈ (finite_support_labeledChainCount l u).toFinset,
          (labeledChainCount l u z : MvPolynomial ℕ ℤ) * schubertPoly ℤ z) =
        ∑ z ∈ (finite_support_labeledChainCount l u).toFinset,
          (labeledChainCount l u z : ℤ) • schubertPolyBasis ℤ z := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [← Int.cast_natCast, ← zsmul_eq_mul, schubertPolyBasis_apply]
    rw [hrewrite, map_sum, Finsupp.finsetSum_apply]
    simp_rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      (schubertPolyBasis ℤ).repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hmem
      simp [hmem]
  rw [heval d, heval d'] at hcoeff
  exact Int.ofNat.inj hcoeff

/-- Cardinality form of label-permutation invariance (`DualSchubNote.tex:369–376`):
$|\mathcal{C}_{\mathbf{d}}(u, w)| = |\mathcal{C}_{\mathbf{d}'}(u, w)|$ whenever
$\mathbf{d} \sim \mathbf{d}'$. -/
theorem card_labeledChain_perm {d d' : List ℕ} (h : d.Perm d') (u w : SymmInf) :
    Fintype.card {C : LabeledChain u w // C.labels = d} =
      Fintype.card {C : LabeledChain u w // C.labels = d'} := by
  rw [card_labeledChain_eq_labeledChainCount, card_labeledChain_eq_labeledChainCount,
    labeledChainCount_perm h]

end LabelPermutationInvariance

section SkewAdjointness

/-- Multiplication by $x_i$ is adjoint to $\partial/\partial x_i$ under `MvPolynomial.fischerBilin`.
-/
theorem fischerBilin_X_mul_left (R : Type*) [CommRing R] (i : ℕ)
    (f g : MvPolynomial ℕ R) :
    MvPolynomial.fischerBilin ℕ R (MvPolynomial.X i * f) g =
      MvPolynomial.fischerBilin ℕ R f (MvPolynomial.pderiv i g) := by
  rw [← MvPolynomial.constantCoeff_diffOp_eq_fischerBilin,
    ← MvPolynomial.constantCoeff_diffOp_eq_fischerBilin, mul_comm, MvPolynomial.diffOp_mul]
  simp [MvPolynomial.diffOp_X]

private lemma pderiv_finset_prod {R ι : Type*} [CommRing R] [DecidableEq ι]
    (i : ℕ) (s : Finset ι) (g : ι → MvPolynomial ℕ R) :
    MvPolynomial.pderiv i (∏ j ∈ s, g j) =
      ∑ m ∈ s, MvPolynomial.pderiv i (g m) * ∏ j ∈ s.erase m, g j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, MvPolynomial.pderiv_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hne : a ≠ m := fun h ↦ ha (h ▸ hm)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha]), mul_left_comm]

private lemma pderiv_xDiff (A : Type*) [CommRing A] (i k : ℕ) [Decidable (k = i)]
    [Decidable (k + 1 = i)] :
    MvPolynomial.pderiv i (xDiff A k) =
      (if k = i then (1 : MvPolynomial ℕ A) else 0) -
        (if k + 1 = i then (1 : MvPolynomial ℕ A) else 0) := by
  rw [xDiff_def, map_sub]
  congr 1
  · by_cases h : k = i
    · subst h; simp
    · simp [h, MvPolynomial.pderiv_X_of_ne h]
  · by_cases h : k + 1 = i
    · subst h; simp
    · simp [h, MvPolynomial.pderiv_X_of_ne h]

private lemma list_ofFn_insertNth_perm {α : Type*} {q : ℕ} (m : Fin (q + 1)) (a : α)
    (g : Fin q → α) : (List.ofFn (m.insertNth a g)).Perm (a :: List.ofFn g) := by
  classical
  rw [List.perm_iff_count]
  intro x
  have hcount : ∀ (n : ℕ) (f : Fin n → α),
      (List.ofFn f).count x = ∑ t : Fin n, if f t = x then 1 else 0 := fun n ↦ by
    induction n with
    | zero => intro f; simp
    | @succ n ih =>
      intro f
      rw [List.ofFn_succ, List.count_cons, ih, Fin.sum_univ_succ]
      by_cases h0 : f 0 = x <;> simp [h0, Nat.add_comm]
  rw [List.count_cons, hcount, hcount, Fin.sum_univ_succAbove _ m]
  simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, beq_iff_eq, add_comm]

private lemma sum_bounded_lists_eq_fin {M : Type*} [AddCommMonoid M] (N p : ℕ)
    (F : List ℕ → M) :
    ∑ d ∈ (finite_lists_of_bounded N p).toFinset, F d =
      ∑ f : Fin p → Fin N, F (List.ofFn fun j ↦ (f j).1) := by
  classical
  have him : (finite_lists_of_bounded N p).toFinset =
      (Finset.univ : Finset (Fin p → Fin N)).image (fun f ↦ List.ofFn fun j ↦ (f j).1) := by
    ext d
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨hlen, hbd⟩
      refine ⟨fun j ↦ ⟨d[j.1]'(hlen.symm ▸ j.2), hbd _ (List.getElem_mem _)⟩,
        List.ext_getElem (by simp [hlen]) fun j hj _ ↦ by simp⟩
    · rintro ⟨f, rfl⟩
      refine ⟨by simp, fun r hr ↦ ?_⟩
      obtain ⟨j, _, rfl⟩ := List.mem_ofFn.mp hr
      exact (f j).2
  rw [him, Finset.sum_image]
  intro f₁ _ f₂ _ h
  funext j
  ext
  simpa using congrArg (fun l : List ℕ ↦ l[j.1]?) h

private def insertNthEquiv {N q : ℕ} (m : Fin (q + 1)) :
    (Fin (q + 1) → Fin N) ≃ Fin N × (Fin q → Fin N) where
  toFun f := (f m, m.removeNth f)
  invFun p := m.insertNth p.1 p.2
  left_inv f := by
    funext j
    by_cases hj : j = m
    · subst hj; simp
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      simp [Fin.removeNth]
  right_inv p := by
    rcases p with ⟨k, h⟩
    ext1
    · simp
    · funext j; simp [Fin.removeNth]

private lemma pderiv_skewDualSchubert_aux (A : Type*) [CommRing A] [Algebra ℚ A]
    (i : ℕ) (u w : SymmInf) :
    MvPolynomial.pderiv i (skewDualSchubert A u w) =
      (∑ z ∈ kBruhatCovers i u, skewDualSchubert A z w) -
        (if i = 0 then 0 else ∑ z ∈ kBruhatCovers (i - 1) u, skewDualSchubert A z w) := by
  classical
  have hzero_len : ∀ (k : ℕ), coxeterLength w ≤ coxeterLength u →
      ∑ z ∈ kBruhatCovers k u, skewDualSchubert A z w = 0 := fun k hle ↦ by
    refine Finset.sum_eq_zero fun z hz ↦ skewDualSchubert_eq_zero_of_not_bruhatLE A fun hzw ↦ ?_
    have h1 := (mem_kBruhatCovers_iff.mp hz).bruhatCover.length_eq
    have h2 := hzw.length_le
    omega
  by_cases hlen : coxeterLength w ≤ coxeterLength u
  · have hsub0 : coxeterLength w - coxeterLength u = 0 := Nat.sub_eq_zero_of_le hlen
    have hlhs : MvPolynomial.pderiv i (skewDualSchubert A u w) = 0 := by
      rw [skewDualSchubert_eq_labeledChain_sum, hsub0, Nat.factorial_zero, Nat.cast_one,
        div_one, map_one, one_smul, map_sum]
      refine Finset.sum_eq_zero fun C _ ↦ ?_
      have hlab : C.labels = [] := List.length_eq_zero_iff.mp (by rw [C.labels_length, hsub0])
      rw [hlab, List.map_nil, List.prod_nil, MvPolynomial.pderiv_one]
    rw [hlhs, hzero_len i hlen]
    split_ifs <;> simp [hzero_len (i - 1) hlen]
  · obtain ⟨q, hq⟩ : ∃ q : ℕ, coxeterLength w - coxeterLength u = q + 1 :=
      ⟨coxeterLength w - coxeterLength u - 1, by omega⟩
    obtain ⟨N₀, hw₀⟩ := exists_mem_symmSubgroup w
    set N : ℕ := max N₀ (i + 2)
    have hw : w ∈ symmSubgroup N := symmSubgroup_mono (le_max_left _ _) hw₀
    have hiN : i < N := by omega
    rw [skewDualSchubert_eq_sum_labeledChainCount A u w N hw, hq,
      sum_bounded_lists_eq_fin N (q + 1)]
    have hpderiv_smul : ∀ (a : A) (p : MvPolynomial ℕ A),
        MvPolynomial.pderiv i (a • p) = a • MvPolynomial.pderiv i p := fun a p ↦ by
      rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, MvPolynomial.pderiv_C_mul]
    have hprod_ofFn : ∀ {p : ℕ} (f : Fin p → Fin N),
        ((List.ofFn fun j : Fin p ↦ (f j).1).map (xDiff A)).prod =
          ∏ j : Fin p, xDiff A (f j).1 := fun f ↦ by
      rw [List.map_ofFn, List.prod_ofFn]; rfl
    simp_rw [hprod_ofFn]
    rw [hpderiv_smul, map_sum]
    have hterm : ∀ f : Fin (q + 1) → Fin N,
        MvPolynomial.pderiv i ((labeledChainCount (List.ofFn fun j ↦ (f j).1) u w : A) •
          ∏ j : Fin (q + 1), xDiff A (f j).1) =
        ∑ m : Fin (q + 1),
          (labeledChainCount (List.ofFn fun j ↦ (f j).1) u w : A) •
            (MvPolynomial.pderiv i (xDiff A (f m).1) *
              ∏ j : Fin q, xDiff A (f (m.succAbove j)).1) := fun f ↦ by
      rw [hpderiv_smul, pderiv_finset_prod, Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      congr 2
      symm
      exact Finset.prod_bij (s := Finset.univ) (t := Finset.univ.erase m)
        (f := fun j : Fin q ↦ xDiff A (f (m.succAbove j)).1)
        (g := fun j : Fin (q + 1) ↦ xDiff A (f j).1)
        (fun j _ ↦ m.succAbove j)
        (fun j _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne m j, Finset.mem_univ _⟩)
        (fun j₁ _ j₂ _ h ↦ Fin.succAbove_right_injective h)
        (fun t ht ↦ by
          obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp ht).1
          exact ⟨j, Finset.mem_univ _, hj⟩)
        (fun _ _ ↦ rfl)
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hm_const : ∀ m : Fin (q + 1),
        (∑ f : Fin (q + 1) → Fin N,
          (labeledChainCount (List.ofFn fun j ↦ (f j).1) u w : A) •
            (MvPolynomial.pderiv i (xDiff A (f m).1) *
              ∏ j : Fin q, xDiff A (f (m.succAbove j)).1)) =
        ∑ k : Fin N, MvPolynomial.pderiv i (xDiff A k.1) *
          ∑ z ∈ kBruhatCovers k.1 u,
            ∑ h : Fin q → Fin N,
              (labeledChainCount (List.ofFn fun j ↦ (h j).1) z w : A) •
                ∏ j : Fin q, xDiff A (h j).1 := fun m ↦ by
      rw [Fintype.sum_equiv (insertNthEquiv (N := N) m) _
        (fun p : Fin N × (Fin q → Fin N) ↦
          (labeledChainCount (p.1.1 :: List.ofFn fun j ↦ (p.2 j).1) u w : A) •
            (MvPolynomial.pderiv i (xDiff A p.1.1) *
              ∏ j : Fin q, xDiff A (p.2 j).1))
        (fun f ↦ by
          have hfun : (fun j : Fin (q + 1) ↦ (f j).1) =
              m.insertNth (f m).1 (fun j ↦ (f (m.succAbove j)).1) := by
            funext j
            by_cases hj : j = m
            · subst hj; simp
            · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj; simp
          have hf_perm : (List.ofFn fun j ↦ (f j).1).Perm
              ((f m).1 :: List.ofFn fun j ↦ (f (m.succAbove j)).1) := by
            rw [hfun]
            exact list_ofFn_insertNth_perm m (f m).1 fun j ↦ (f (m.succAbove j)).1
          rw [labeledChainCount_perm hf_perm]
          dsimp only [insertNthEquiv, Fin.removeNth]
          rfl)]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      simp_rw [labeledChainCount_cons, Nat.cast_sum, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      exact (mul_smul_comm _ _ _).symm
    simp_rw [hm_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul A, smul_smul]
    have hscale : algebraMap ℚ A (1 / ((q + 1).factorial : ℚ)) * ((q + 1 : ℕ) : A) =
        algebraMap ℚ A (1 / (q.factorial : ℚ)) := by
      rw [← map_natCast (algebraMap ℚ A), ← map_mul]
      congr 1
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hne : ((q : ℚ) + 1) ≠ 0 := by positivity
      field_simp
    rw [hscale]
    have hsub_z : ∀ (k : ℕ) (z : SymmInf), z ∈ kBruhatCovers k u →
        algebraMap ℚ A (1 / (q.factorial : ℚ)) •
          (∑ h : Fin q → Fin N,
            (labeledChainCount (List.ofFn fun j ↦ (h j).1) z w : A) •
              ∏ j : Fin q, xDiff A (h j).1) =
        skewDualSchubert A z w := fun k z hz ↦ by
      by_cases hzw : BruhatLE z w
      · have hzlen : coxeterLength z = coxeterLength u + 1 :=
          (mem_kBruhatCovers_iff.mp hz).bruhatCover.length_eq
        have hzq : coxeterLength w - coxeterLength z = q := by omega
        rw [skewDualSchubert_eq_sum_labeledChainCount A z w N hw, hzq,
          sum_bounded_lists_eq_fin N q]
        simp_rw [hprod_ofFn]
      · rw [skewDualSchubert_eq_zero_of_not_bruhatLE A hzw]
        have h0 : ∀ h : Fin q → Fin N,
            labeledChainCount (List.ofFn fun j ↦ (h j).1) z w = 0 := fun h ↦ by
          by_contra hne
          rw [← card_labeledChain_eq_labeledChainCount] at hne
          obtain ⟨C⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hne)
          exact hzw C.1.toBruhatChain.bruhatLE
        simp [h0]
    have hsplit_k : (∑ k : Fin N, MvPolynomial.pderiv i (xDiff A k.1) *
        ∑ z ∈ kBruhatCovers k.1 u,
          ∑ h : Fin q → Fin N,
            (labeledChainCount (List.ofFn fun j ↦ (h j).1) z w : A) •
              ∏ j : Fin q, xDiff A (h j).1) =
        ∑ k : Fin N, ((if k.1 = i then (1 : MvPolynomial ℕ A) else 0) -
            (if k.1 + 1 = i then (1 : MvPolynomial ℕ A) else 0)) *
          ∑ z ∈ kBruhatCovers k.1 u,
            ∑ h : Fin q → Fin N,
              (labeledChainCount (List.ofFn fun j ↦ (h j).1) z w : A) •
                ∏ j : Fin q, xDiff A (h j).1 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pderiv_xDiff]
    rw [hsplit_k]
    simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
    rw [smul_sub]
    have hterm_left :
        algebraMap ℚ A (1 / (q.factorial : ℚ)) •
          ∑ k : Fin N, (if k.1 = i then
            ∑ z ∈ kBruhatCovers k.1 u,
              ∑ h : Fin q → Fin N,
                (labeledChainCount (List.ofFn fun j ↦ (h j).1) z w : A) •
                  ∏ j : Fin q, xDiff A (h j).1
          else 0) =
        ∑ z ∈ kBruhatCovers i u, skewDualSchubert A z w := by
      rw [Finset.sum_eq_single ⟨i, hiN⟩]
      · rw [ite_eq_left rfl, Finset.smul_sum]
        exact Finset.sum_congr rfl fun z hz ↦ hsub_z i z hz
      · intro k _ hne
        have hne' : k.1 ≠ i := fun h ↦ hne (Fin.ext (by dsimp only; omega))
        simp [hne']
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hterm_right :
        algebraMap ℚ A (1 / (q.factorial : ℚ)) •
          ∑ k : Fin N, (if k.1 + 1 = i then
            ∑ z ∈ kBruhatCovers k.1 u,
              ∑ h : Fin q → Fin N,
                (labeledChainCount (List.ofFn fun j ↦ (h j).1) z w : A) •
                  ∏ j : Fin q, xDiff A (h j).1
          else 0) =
        if i = 0 then 0 else ∑ z ∈ kBruhatCovers (i - 1) u, skewDualSchubert A z w := by
      split_ifs with hi0
      · subst hi0
        simp
      · rw [Finset.sum_eq_single ⟨i - 1, by omega⟩]
        · have heq : i - 1 + 1 = i := by omega
          rw [ite_eq_left (show (⟨i - 1, by omega⟩ : Fin N).1 + 1 = i by dsimp only; omega),
            Finset.smul_sum]
          exact Finset.sum_congr rfl fun z hz ↦ hsub_z (i - 1) z hz
        · intro k _ hne
          have hne' : k.1 + 1 ≠ i := fun h ↦ hne (Fin.ext (by dsimp only; omega))
          simp [hne']
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hterm_left, hterm_right]

/-- Partial derivative $\partial/\partial x_0$ of `skewDualSchubert A u w` (`DualSchubNote.tex:312`
adjointness ingredient). -/
theorem pderiv_zero_skewDualSchubert (A : Type*) [CommRing A] [Algebra ℚ A] (u w : SymmInf) :
    MvPolynomial.pderiv 0 (skewDualSchubert A u w) =
      ∑ z ∈ kBruhatCovers 0 u, skewDualSchubert A z w := by
  simpa using pderiv_skewDualSchubert_aux A 0 u w

/-- Partial derivative $\partial/\partial x_{i+1}$ of `skewDualSchubert A u w`. -/
theorem pderiv_succ_skewDualSchubert (A : Type*) [CommRing A] [Algebra ℚ A]
    (i : ℕ) (u w : SymmInf) :
    MvPolynomial.pderiv (i + 1) (skewDualSchubert A u w) =
      (∑ z ∈ kBruhatCovers (i + 1) u, skewDualSchubert A z w) -
        ∑ z ∈ kBruhatCovers i u, skewDualSchubert A z w := by
  simpa using pderiv_skewDualSchubert_aux A (i + 1) u w

private lemma constantCoeff_skewDualSchubert (A : Type*) [CommRing A] [Algebra ℚ A]
    (u w : SymmInf) [Decidable (u = w)] :
    MvPolynomial.constantCoeff (skewDualSchubert A u w) = if u = w then 1 else 0 := by
  by_cases huw : u = w
  · subst huw; simp
  · rw [ite_eq_right huw]
    by_cases hlen : coxeterLength u < coxeterLength w
    · rw [MvPolynomial.constantCoeff_eq]
      exact (skewDualSchubert_isHomogeneous A u w).coeff_eq_zero (by simp; omega)
    · have hnot : ¬ BruhatLE u w := fun hle ↦ by
        rcases Relation.ReflTransGen.cases_head ((bruhatLE_def u w).mp hle) with
          heq | ⟨z, hcov, hzw⟩
        · exact huw heq
        · have h1 := hcov.length_eq
          have h2 := ((bruhatLE_def z w).mpr hzw).length_le
          omega
      rw [skewDualSchubert_eq_zero_of_not_bruhatLE A hnot, map_zero]

/-- Skewing a dual Schubert polynomial is adjoint to multiplying by a Schubert polynomial
(`DualSchubNote.tex:310–313`):
$\langle f, \mathfrak{D}_{u, w} \rangle = \langle f \cdot \mathfrak{S}_u, \mathfrak{D}_w \rangle$.
-/
theorem fischerBilin_mul_schubertPoly_skewDualSchubert (A : Type*) [CommRing A] [Algebra ℚ A]
    (f : MvPolynomial ℕ A) (u w : SymmInf) :
    MvPolynomial.fischerBilin ℕ A f (skewDualSchubert A u w) =
      MvPolynomial.fischerBilin ℕ A (f * schubertPoly A u) (dualSchubert A w) := by
  classical
  induction f using MvPolynomial.induction_on generalizing u with
  | C a =>
    rw [MvPolynomial.fischerBilin_C_left, constantCoeff_skewDualSchubert,
      ← MvPolynomial.smul_eq_C_mul, map_smul, LinearMap.smul_apply, smul_eq_mul,
      (isDualSchubert_iff A w (dualSchubert A w)).mp (isDualSchubert_dualSchubert A w) u]
  | add f₁ f₂ ih₁ ih₂ =>
    rw [add_mul, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ih₁, ih₂]
  | mul_X f i ih =>
    rw [mul_comm f (MvPolynomial.X i), fischerBilin_X_mul_left]
    cases i with
    | zero =>
      rw [pderiv_zero_skewDualSchubert, map_sum]
      simp_rw [ih]
      rw [← LinearMap.sum_apply, ← map_sum, ← Finset.mul_sum, ← monk_formula A u 0,
        schubertPoly_simpleReflection_zero, mul_assoc, mul_left_comm]
    | succ k =>
      rw [pderiv_succ_skewDualSchubert, map_sub, map_sum, map_sum]
      simp_rw [ih]
      rw [← LinearMap.sum_apply, ← map_sum, ← LinearMap.sum_apply, ← map_sum,
        ← LinearMap.sub_apply, ← map_sub, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub,
        ← monk_formula A u (k + 1), ← monk_formula A u k, ← sub_mul,
        schubertPoly_simpleReflection, schubertPoly_simpleReflection,
        Finset.sum_range_succ, add_sub_cancel_left, mul_assoc, mul_left_comm]

/-- Pairing a Schubert product against $\mathfrak{D}_w$ gives the Littlewood–Richardson coefficient
(`DualSchubNote.tex:312`):
$\langle \mathfrak{S}_u \cdot \mathfrak{S}_v, \mathfrak{D}_w \rangle = c_{uv}^w$. -/
theorem fischerBilin_schubertPoly_mul_dualSchubert (A : Type*) [CommRing A] [Algebra ℚ A]
    (u v w : SymmInf) :
    MvPolynomial.fischerBilin ℕ A (schubertPoly A u * schubertPoly A v) (dualSchubert A w) =
      lrCoeff A u v w := by
  classical
  rw [schubertPoly_mul_eq_sum, map_sum, LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
    (isDualSchubert_iff A w (dualSchubert A w)).mp (isDualSchubert_dualSchubert A w),
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · rw [lrCoeff_def]
    exact (Finsupp.notMem_support_iff.mp hmem).symm

/-- Skew-adjointness pairing (`DualSchubNote.tex:312`):
$\langle \mathfrak{S}_v, \mathfrak{D}_{u, w} \rangle = c_{uv}^w$. -/
theorem fischerBilin_schubertPoly_skewDualSchubert (A : Type*) [CommRing A] [Algebra ℚ A]
    (u v w : SymmInf) :
    MvPolynomial.fischerBilin ℕ A (schubertPoly A v) (skewDualSchubert A u w) =
      lrCoeff A u v w := by
  rw [fischerBilin_mul_schubertPoly_skewDualSchubert, fischerBilin_schubertPoly_mul_dualSchubert,
    lrCoeff_comm]

/-- Polynomials over a $\mathbb{Q}$-algebra are uniquely determined by their `fischerBilin` pairings
against all Schubert polynomials. -/
theorem eq_of_forall_fischerBilin_schubertPoly_eq {A : Type*} [CommRing A] [Algebra ℚ A]
    {g₁ g₂ : MvPolynomial ℕ A}
    (h : ∀ v : SymmInf,
      MvPolynomial.fischerBilin ℕ A (schubertPoly A v) g₁ =
        MvPolynomial.fischerBilin ℕ A (schubertPoly A v) g₂) :
    g₁ = g₂ := by
  classical
  ext β
  have hmon : MvPolynomial.monomial β (1 : A) =
      ∑ u ∈ ((schubertPolyBasis A).repr (MvPolynomial.monomial β 1)).support,
        (schubertPolyBasis A).repr (MvPolynomial.monomial β 1) u • schubertPoly A u := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
      ((schubertPolyBasis A).linearCombination_repr (MvPolynomial.monomial β 1)).symm
  have hpair : MvPolynomial.fischerBilin ℕ A (MvPolynomial.monomial β 1) g₁ =
      MvPolynomial.fischerBilin ℕ A (MvPolynomial.monomial β 1) g₂ := by
    conv_lhs => rw [hmon]
    conv_rhs => rw [hmon]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [h u]
  have hmon_bilin : ∀ g : MvPolynomial ℕ A,
      MvPolynomial.fischerBilin ℕ A (MvPolynomial.monomial β 1) g =
        (MvPolynomial.multiFactorial β : A) * g.coeff β := fun g ↦ by
    rw [MvPolynomial.fischerBilin_def,
      Finset.sum_subset MvPolynomial.support_monomial_subset
        (fun γ _ hγ ↦ by simp [MvPolynomial.notMem_support_iff.mp hγ])]
    simp
  rw [hmon_bilin, hmon_bilin] at hpair
  have hunit : IsUnit (algebraMap ℚ A (MvPolynomial.multiFactorial β : ℚ)) :=
    (IsUnit.mk0 (MvPolynomial.multiFactorial β : ℚ)
      (Nat.cast_ne_zero.mpr (MvPolynomial.multiFactorial_ne_zero β))).map (algebraMap ℚ A)
  rw [← map_natCast (algebraMap ℚ A)] at hpair
  exact hunit.mul_left_cancel hpair

/-- **Skew dual Schubert expansion** (`\label{eq:skew}`, `DualSchubNote.tex:317–319`):
$\mathfrak{D}_{u, w} = \sum_v c_{uv}^w \mathfrak{D}_{1, v}$. -/
theorem skewDualSchubert_eq_sum_lrCoeff (A : Type*) [CommRing A] [Algebra ℚ A]
    (u w : SymmInf) :
    skewDualSchubert A u w =
      ∑ v ∈ (finite_support_lrCoeff_middle (R := A) u w).toFinset,
        lrCoeff A u v w • skewDualSchubert A 1 v := by
  classical
  refine eq_of_forall_fischerBilin_schubertPoly_eq fun v₀ ↦ ?_
  rw [fischerBilin_schubertPoly_skewDualSchubert, map_sum]
  simp only [map_smul, smul_eq_mul, ← dualSchubert_eq_skewDualSchubert_one A]
  simp_rw [(isDualSchubert_iff A _ _).mp (isDualSchubert_dualSchubert A _) v₀]
  simp only [mul_ite, mul_one, mul_zero]
  by_cases hmem : v₀ ∈ (finite_support_lrCoeff_middle (R := A) u w).toFinset
  · rw [Finset.sum_eq_single v₀ (fun v _ hne ↦ by simp [hne.symm]) (fun h ↦ absurd hmem h),
      ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun v hv ↦ by simp [show v₀ ≠ v from fun h ↦ hmem (h ▸ hv)]]
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hmem
    exact hmem

/-- Skew dual Schubert expansion written in terms of `dualSchubert A v`. -/
theorem skewDualSchubert_eq_sum_lrCoeff_dualSchubert (A : Type*) [CommRing A] [Algebra ℚ A]
    (u w : SymmInf) :
    skewDualSchubert A u w =
      ∑ v ∈ (finite_support_lrCoeff_middle (R := A) u w).toFinset,
        lrCoeff A u v w • dualSchubert A v := by
  rw [skewDualSchubert_eq_sum_lrCoeff]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [dualSchubert_eq_skewDualSchubert_one]

end SkewAdjointness

section ChainSymmetry

/-- **Labeled chain symmetry** (`\label{c:chain-symmetry}`, `DualSchubNote.tex:321–327`):
$|\mathcal{C}_{\mathbf{d}}(u, w)| = \sum_v c_{uv}^w |\mathcal{C}_{\mathbf{d}}(1, v)|$. -/
theorem labeledChainCount_eq_sum_lrCoeff (A : Type*) [CommRing A]
    (d : List ℕ) (u w : SymmInf) :
    (labeledChainCount d u w : A) =
      ∑ v ∈ (finite_support_lrCoeff_middle (R := A) u w).toFinset,
        lrCoeff A u v w * (labeledChainCount d 1 v : A) := by
  classical
  have h1 := iterated_monk_formula ℤ d u
  have h2 := congrArg (· * schubertPoly ℤ u) (iterated_monk_formula ℤ d 1)
  rw [schubertPoly_one, mul_one, h1] at h2
  rw [Finset.sum_mul] at h2
  have h2' :
      (∑ v ∈ (finite_support_labeledChainCount d 1).toFinset,
        (labeledChainCount d 1 v : MvPolynomial ℕ ℤ) * schubertPoly ℤ v * schubertPoly ℤ u) =
      ∑ v ∈ (finite_support_labeledChainCount d 1).toFinset,
        ∑ z ∈ ((schubertPolyBasis ℤ).repr (schubertPoly ℤ v * schubertPoly ℤ u)).support,
          (labeledChainCount d 1 v : ℤ) • (lrCoeff ℤ u v z • schubertPolyBasis ℤ z) := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    conv_lhs => rw [mul_assoc, schubertPoly_mul_eq_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [lrCoeff_comm, ← schubertPolyBasis_apply (R := ℤ) z,
      ← Int.cast_natCast (labeledChainCount d 1 v), ← zsmul_eq_mul]
  rw [h2'] at h2
  have hcoeff := congrArg (fun p ↦ (schubertPolyBasis ℤ).repr p w) h2
  have hLHS :
      (schubertPolyBasis ℤ).repr
        (∑ z ∈ (finite_support_labeledChainCount d u).toFinset,
          (labeledChainCount d u z : MvPolynomial ℕ ℤ) * schubertPoly ℤ z) w =
      (labeledChainCount d u w : ℤ) := by
    have hrw :
        (∑ z ∈ (finite_support_labeledChainCount d u).toFinset,
          (labeledChainCount d u z : MvPolynomial ℕ ℤ) * schubertPoly ℤ z) =
        ∑ z ∈ (finite_support_labeledChainCount d u).toFinset,
          (labeledChainCount d u z : ℤ) • schubertPolyBasis ℤ z := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [← Int.cast_natCast, ← zsmul_eq_mul, schubertPolyBasis_apply]
    rw [hrw, map_sum, Finsupp.finsetSum_apply]
    simp_rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      (schubertPolyBasis ℤ).repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hmem
      simp [hmem]
  have hRHS :
      (schubertPolyBasis ℤ).repr
        (∑ v ∈ (finite_support_labeledChainCount d 1).toFinset,
          ∑ z ∈ ((schubertPolyBasis ℤ).repr (schubertPoly ℤ v * schubertPoly ℤ u)).support,
            (labeledChainCount d 1 v : ℤ) • (lrCoeff ℤ u v z • schubertPolyBasis ℤ z)) w =
      ∑ v ∈ (finite_support_labeledChainCount d 1).toFinset,
        lrCoeff ℤ u v w * (labeledChainCount d 1 v : ℤ) := by
    rw [map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [map_sum, Finsupp.finsetSum_apply]
    simp_rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      (schubertPolyBasis ℤ).repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq']
    split_ifs with hmem
    · rw [mul_comm]
    · have h0 : lrCoeff ℤ u v w = 0 := by
        rw [lrCoeff_comm, lrCoeff_def]
        exact Finsupp.notMem_support_iff.mp hmem
      simp [h0]
  rw [hLHS, hRHS] at hcoeff
  have hcast := congrArg (algebraMap ℤ A) hcoeff
  rw [map_natCast, map_sum] at hcast
  simp_rw [map_mul, map_natCast, ← lrCoeff_eq_algebraMap_int] at hcast
  rw [hcast]
  set S₁ := (finite_support_labeledChainCount d 1).toFinset
  set S₂ := (finite_support_lrCoeff_middle (R := A) u w).toFinset
  refine Eq.trans (Finset.sum_subset (Finset.subset_union_left (s₁ := S₁) (s₂ := S₂))
    fun v _ hnot ↦ ?_) (Finset.sum_subset (Finset.subset_union_right (s₁ := S₁) (s₂ := S₂))
    fun v _ hnot ↦ ?_).symm
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hnot
    simp [hnot]
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hnot
    simp [hnot]

/-- Cardinality form of `\label{c:chain-symmetry}` (`DualSchubNote.tex:325`):
$|\mathcal{C}_{\mathbf{d}}(u, w)| = \sum_v c_{uv}^w |\mathcal{C}_{\mathbf{d}}(1, v)|$. -/
theorem card_labeledChain_eq_sum_lrCoeff (A : Type*) [CommRing A]
    (d : List ℕ) (u w : SymmInf) :
    (Fintype.card {C : LabeledChain u w // C.labels = d} : A) =
      ∑ v ∈ (finite_support_lrCoeff_middle (R := A) u w).toFinset,
        lrCoeff A u v w * (Fintype.card {C : LabeledChain 1 v // C.labels = d} : A) := by
  simp_rw [card_labeledChain_eq_labeledChainCount]
  exact labeledChainCount_eq_sum_lrCoeff A d u w

end ChainSymmetry

section UnlabeledRepairAndErratumThree

/-- Number of $k$-Bruhat labels `b - a` on a Bruhat cover $v = u (a, b)$ ($a < b$), or `0` if
`BruhatCover u v` does not hold. -/
noncomputable def coverMultiplicity (u v : SymmInf) : ℕ :=
  @dite ℕ (BruhatCover u v) (Classical.propDecidable _)
    (fun h ↦ ((bruhatCover_def u v).mp h).choose_spec.choose -
      ((bruhatCover_def u v).mp h).choose)
    (fun _ ↦ 0)

/-- Definitional unfolding of `coverMultiplicity`. -/
lemma coverMultiplicity_def (u v : SymmInf) :
    coverMultiplicity u v =
      @dite ℕ (BruhatCover u v) (Classical.propDecidable _)
        (fun h ↦ ((bruhatCover_def u v).mp h).choose_spec.choose -
          ((bruhatCover_def u v).mp h).choose)
        (fun _ ↦ 0) :=
  (rfl)

/-- On a Bruhat cover $v = u (a, b)$ ($a < b$), `coverMultiplicity u v = b - a`. -/
theorem coverMultiplicity_eq {u : SymmInf} {a b : ℕ} (hab : a < b)
    (hlen : coxeterLength (u * swapPerm a b) = coxeterLength u + 1) :
    coverMultiplicity u (u * swapPerm a b) = b - a := by
  have hcov : BruhatCover u (u * swapPerm a b) :=
    (bruhatCover_def _ _).mpr ⟨a, b, hab, rfl, hlen⟩
  rw [coverMultiplicity_def]
  split_ifs
  set a' := ((bruhatCover_def u (u * swapPerm a b)).mp hcov).choose
  set b' := ((bruhatCover_def u (u * swapPerm a b)).mp hcov).choose_spec.choose
  have hspec := ((bruhatCover_def u (u * swapPerm a b)).mp hcov).choose_spec.choose_spec
  obtain ⟨ha, hb⟩ := BruhatCover.unique_swap hspec.1 hab hspec.2.1.symm
  change b' - a' = b - a
  rw [show a' = a from ha, show b' = b from hb]

/-- Label-lifting multiplicity $\prod_{i=1}^p (b_i - a_i)$ of a Bruhat chain `C`, counting the
number of `LabeledChain u w` whose underlying Bruhat chain is `C`. -/
noncomputable def BruhatChain.labelMult {u w : SymmInf} (C : BruhatChain u w) : ℕ :=
  ∏ i : Fin C.length,
    coverMultiplicity
      (C.vertices[i.1]'(by have := C.length_def; have := C.vertices_length; omega))
      (C.vertices[i.1 + 1]'(by have := C.length_def; have := C.vertices_length; omega))

/-- Definitional unfolding of `BruhatChain.labelMult`. -/
lemma BruhatChain.labelMult_def {u w : SymmInf} (C : BruhatChain u w) :
    C.labelMult = ∏ i : Fin C.length,
      coverMultiplicity
        (C.vertices[i.1]'(by have := C.length_def; have := C.vertices_length; omega))
        (C.vertices[i.1 + 1]'(by have := C.length_def; have := C.vertices_length; omega)) :=
  (rfl)

private lemma card_labeledChain_eq_sum_labelMult (u w : SymmInf) :
    Fintype.card (LabeledChain u w) = ∑ C : BruhatChain u w, C.labelMult := by
  classical
  obtain ⟨N, hw⟩ := exists_mem_symmSubgroup w
  let S (C : BruhatChain u w) (i : Fin C.length) : Finset ℕ :=
    (Finset.range N).filter fun d ↦
      KBruhatCover d
        (C.vertices[i.1]'(by have := C.length_def; have := C.vertices_length; omega))
        (C.vertices[i.1 + 1]'(by have := C.length_def; have := C.vertices_length; omega))
  have hcov_card : ∀ (C : BruhatChain u w) (i : Fin C.length),
      (S C i).card =
        coverMultiplicity
          (C.vertices[i.1]'(by have := C.length_def; have := C.vertices_length; omega))
          (C.vertices[i.1 + 1]'(by have := C.length_def; have := C.vertices_length; omega)) :=
    fun C i ↦ by
      have hlen_v := C.vertices_length
      have hlen_d := C.length_def
      have hcov : BruhatCover (C.vertices[i.1]'(by omega)) (C.vertices[i.1 + 1]'(by omega)) :=
        (List.isChain_iff_getElem.mp C.isChain) i.1 (by omega)
      have hvi1 : C.vertices[i.1 + 1]'(by omega) ∈ symmSubgroup N :=
        C.mem_symmSubgroup hw _ (List.getElem_mem _)
      obtain ⟨⟨a, b, hab, hbN, heq⟩, _⟩ := hcov.lt_and_mem_symmSubgroup hvi1
      have hlen_step : coxeterLength (C.vertices[i.1]'(by omega) * swapPerm a b) =
          coxeterLength (C.vertices[i.1]'(by omega)) + 1 := heq ▸ hcov.length_eq
      have hS_eq : S C i = Finset.Ico a b := by
        ext d
        simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        rw [heq, kBruhatCover_iff_of_bruhatCover hab hlen_step]
        exact ⟨fun ⟨_, ha, hb⟩ ↦ ⟨ha, hb⟩, fun ⟨ha, hb⟩ ↦ ⟨by omega, ha, hb⟩⟩
      rw [hS_eq, Nat.card_Ico, heq, coverMultiplicity_eq hab hlen_step]
  let toBC (L : LabeledChain u w) : BruhatChain u w :=
    { vertices := L.vertices
      head_eq := L.head_eq
      last_eq := L.last_eq
      isChain := List.isChain_iff_getElem.mpr fun j hj ↦ by
        have hlen := L.length_eq
        exact (L.isCover j (by omega)).bruhatCover }
  let e : (Σ C : BruhatChain u w, ∀ i : Fin C.length, ↥(S C i)) ≃ LabeledChain u w :=
    { toFun := fun ⟨C, f⟩ ↦
        { vertices := C.vertices
          labels := List.ofFn fun i : Fin C.length ↦ (f i).1
          head_eq := C.head_eq
          last_eq := C.last_eq
          length_eq := by rw [List.length_ofFn, C.length_sub, C.vertices_length]
          isCover := fun i hi ↦ by
            rw [List.length_ofFn] at hi
            have hf := (Finset.mem_filter.mp (f ⟨i, hi⟩).2).2
            simpa using hf }
      invFun := fun L ↦
        ⟨toBC L, fun i ↦
          have hi : i.1 < L.labels.length := by
            have h1 := L.length_eq
            have h2 : i.1 < (toBC L).length := i.2
            have h3 : (toBC L).length = L.vertices.length - 1 := (toBC L).length_def
            omega
          ⟨L.labels[i.1]'hi, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (L.mem_labels_lt hw _ (List.getElem_mem _)), by
              simpa [toBC] using L.isCover i.1 hi⟩⟩⟩
      left_inv := fun ⟨C, f⟩ ↦ by
        have hpair : ∀ {C₁ C₂ : BruhatChain u w} (hC : C₁ = C₂)
            {f₁ : ∀ i : Fin C₁.length, ↥(S C₁ i)} {f₂ : ∀ i : Fin C₂.length, ↥(S C₂ i)},
            (∀ (i : Fin C₁.length) (j : Fin C₂.length), i.1 = j.1 → (f₁ i).1 = (f₂ j).1) →
            (⟨C₁, f₁⟩ : Σ C : BruhatChain u w, ∀ i : Fin C.length, ↥(S C i)) = ⟨C₂, f₂⟩ := by
          rintro C₁ C₂ rfl f₁ f₂ hf
          congr 1; funext i; exact Subtype.ext (hf i i rfl)
        refine hpair (BruhatChain.ext rfl) fun i j hij ↦ ?_
        dsimp only
        rw [List.getElem_ofFn]
        exact congrArg (fun k ↦ (f k).1) (Fin.ext hij)
      right_inv := fun L ↦ LabeledChain.ext rfl (List.ext_getElem
        (by rw [List.length_ofFn, (toBC L).length_sub, L.labels_length])
        fun i hi _ ↦ by simp) }
  rw [← Fintype.card_congr e, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [Fintype.card_pi]
  simp_rw [Fintype.card_coe, hcov_card]
  rw [BruhatChain.labelMult_def]

private lemma card_labeledChain_eq_sum_lists {N : ℕ} {u w : SymmInf} (hw : w ∈ symmSubgroup N)
    {p : ℕ} (hp : p = coxeterLength w - coxeterLength u) :
    Fintype.card (LabeledChain u w) =
      ∑ d ∈ (finite_lists_of_bounded N p).toFinset, labeledChainCount d u w := by
  classical
  subst hp
  let B := (finite_lists_of_bounded N (coxeterLength w - coxeterLength u)).toFinset
  let e : LabeledChain u w ≃ Σ d : B, {C : LabeledChain u w // C.labels = d.1} :=
    { toFun := fun C ↦
        ⟨⟨C.labels, (finite_lists_of_bounded N _).mem_toFinset.mpr
          ⟨C.labels_length, C.mem_labels_lt hw⟩⟩, ⟨C, rfl⟩⟩
      invFun := fun ⟨_, C⟩ ↦ C.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨d, ⟨C, hC⟩⟩ ↦ by
        have hpair : ∀ {d₁ d₂ : ↥B} (hd : d₁ = d₂)
            {C₁ : {C : LabeledChain u w // C.labels = d₁.1}}
            {C₂ : {C : LabeledChain u w // C.labels = d₂.1}},
            C₁.1 = C₂.1 →
            (⟨d₁, C₁⟩ : Σ d : ↥B, {C : LabeledChain u w // C.labels = d.1}) = ⟨d₂, C₂⟩ := by
          rintro d₁ d₂ rfl ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ rfl; rfl
        exact hpair (Subtype.ext hC) rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma, ← Finset.sum_coe_sort B]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  exact card_labeledChain_eq_labeledChainCount d.1 u w

/-- **Sharp multiplicity-weighted chain symmetry** (repairing the second claim of
`\label{c:chain-symmetry}`, `DualSchubNote.tex:325`): weighting each unlabeled Bruhat chain by
the number of labelings $\prod_i (b_i - a_i)$ restores equality with the Littlewood–Richardson
expansion:
$\sum_{C \in \mathcal{C}(u, w)} \mathrm{labelMult}(C) = \sum_v c_{uv}^w
\sum_{C \in \mathcal{C}(1, v)} \mathrm{labelMult}(C)$. -/
theorem sum_labelMult_bruhatChain_eq_sum_lrCoeff (A : Type*) [CommRing A] (u w : SymmInf) :
    (∑ C : BruhatChain u w, (C.labelMult : A)) =
      ∑ v ∈ (finite_support_lrCoeff_middle (R := A) u w).toFinset,
        lrCoeff A u v w * ∑ C : BruhatChain 1 v, (C.labelMult : A) := by
  classical
  obtain ⟨N, hw⟩ := exists_mem_symmSubgroup w
  have hcast : ∀ (a b : SymmInf),
      (∑ C : BruhatChain a b, (C.labelMult : A)) = (Fintype.card (LabeledChain a b) : A) :=
    fun a b ↦ by rw [card_labeledChain_eq_sum_labelMult, Nat.cast_sum]
  rw [hcast, card_labeledChain_eq_sum_lists hw rfl, Nat.cast_sum]
  simp_rw [labeledChainCount_eq_sum_lrCoeff A _ u w]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hv
  have hv_mem : v ∈ symmSubgroup N := by
    by_contra hv_not
    exact hv (lrCoeff_eq_zero_of_mem_of_not_mem hw hv_not)
  have hv_len : coxeterLength w - coxeterLength u = coxeterLength v - coxeterLength 1 := by
    have hlen := coxeterLength_eq_add_of_lrCoeff_ne_zero hv
    rw [coxeterLength_one, Nat.sub_zero]
    omega
  rw [← Finset.mul_sum, hcast, card_labeledChain_eq_sum_lists hv_mem hv_len, Nat.cast_sum]

private lemma coxeterLength_eq_one_iff (v : SymmInf) :
    coxeterLength v = 1 ↔ ∃ k : ℕ, v = simpleReflection k := by
  constructor
  · intro hv
    obtain ⟨L, hprod, hlen⟩ := exists_reduced_word v
    rw [hv] at hlen
    rcases L with _ | ⟨k, _ | _⟩
    · simp at hlen
    · exact ⟨k, by simpa [wordProd_cons, wordProd_nil] using hprod.symm⟩
    · simp at hlen
  · rintro ⟨k, rfl⟩
    exact coxeterLength_simpleReflection k

private lemma card_bruhatChain_of_length_add_one {u v : SymmInf} (h : BruhatCover u v) :
    Fintype.card (BruhatChain u v) = 1 := by
  refine Fintype.card_eq_one_iff.mpr ⟨⟨[u, v], rfl, rfl, List.isChain_cons_cons.mpr
    ⟨h, List.isChain_singleton v⟩⟩, fun C ↦ ?_⟩
  have hlen : C.vertices.length = 2 := by
    have := C.vertices_length
    have := h.length_eq
    omega
  rcases hvs : C.vertices with _ | ⟨x, _ | ⟨y, _ | _⟩⟩
  · simp [hvs] at hlen
  · simp [hvs] at hlen
  · have hx := C.head_eq
    have hy := C.last_eq
    simp only [hvs, List.head?_cons, Option.some.injEq] at hx
    simp only [hvs, List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hy
    subst hx hy
    exact BruhatChain.ext hvs
  · simp [hvs] at hlen

/-- **Erratum 3 counterexample** (`DualSchubNote.tex:325`):
at $u = s_0$ and $w = s_1 s_0$, the unlabeled chain count is $|\mathcal{C}(s_0, s_1 s_0)| = 1$,
whereas $\sum_v c_{s_0, v}^{s_1 s_0} |\mathcal{C}(1, v)| = 2$. -/
theorem unlabeled_chain_symmetry_counterexample :
    let u := simpleReflection 0
    let w := simpleReflection 1 * simpleReflection 0
    Fintype.card (BruhatChain u w) = 1 ∧
      (∑ v ∈ (finite_support_lrCoeff_middle (R := ℤ) u w).toFinset,
        lrCoeff ℤ u v w * (Fintype.card (BruhatChain 1 v) : ℤ)) = 2 ∧
      (Fintype.card (BruhatChain u w) : ℤ) ≠
        ∑ v ∈ (finite_support_lrCoeff_middle (R := ℤ) u w).toFinset,
          lrCoeff ℤ u v w * (Fintype.card (BruhatChain 1 v) : ℤ) := by
  classical
  set u := simpleReflection 0
  set w := simpleReflection 1 * simpleReflection 0
  have hwu : w = u * swapPerm 0 2 := by
    ext i
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i) with rfl | rfl | rfl | hi
    · simp [w, u, Subgroup.coe_mul, Equiv.Perm.mul_apply, coe_simpleReflection, coe_swapPerm,
        Equiv.swap_apply_def]
    · simp [w, u, Subgroup.coe_mul, Equiv.Perm.mul_apply, coe_simpleReflection, coe_swapPerm,
        Equiv.swap_apply_def]
    · simp [w, u, Subgroup.coe_mul, Equiv.Perm.mul_apply, coe_simpleReflection, coe_swapPerm,
        Equiv.swap_apply_def]
    · have h0 : i ≠ 0 := by omega
      have h1 : i ≠ 1 := by omega
      have h2 : i ≠ 2 := by omega
      simp [w, u, Subgroup.coe_mul, Equiv.Perm.mul_apply, coe_simpleReflection, coe_swapPerm,
        Equiv.swap_apply_def, h0, h1, h2]
  have hlen_u : coxeterLength u = 1 := coxeterLength_simpleReflection 0
  have hlen_w : coxeterLength w = 2 := coxeterLength_sr_mul_sr (by omega)
  have hlen_cov : coxeterLength (u * swapPerm 0 2) = coxeterLength u + 1 := by
    rw [← hwu]; omega
  have hcov_uw : BruhatCover u w :=
    (bruhatCover_def _ _).mpr ⟨0, 2, by omega, hwu, hwu ▸ hlen_cov⟩
  have hcard_uw : Fintype.card (BruhatChain u w) = 1 :=
    card_bruhatChain_of_length_add_one hcov_uw
  have hlr_val : ∀ k : ℕ, lrCoeff ℤ u (simpleReflection k) w = if k < 2 then 1 else 0 :=
    fun k ↦ by
      have hm := congrArg (fun p ↦ (schubertPolyBasis ℤ).repr p w) (monk_formula ℤ u k)
      rw [lrCoeff_comm, lrCoeff_def, hm, map_sum, Finsupp.finsetSum_apply]
      simp_rw [← schubertPolyBasis_apply (R := ℤ), (schubertPolyBasis ℤ).repr_self,
        Finsupp.single_apply, Finset.sum_ite_eq']
      by_cases hk : k < 2
      · have hmem : w ∈ kBruhatCovers k u := by
          rw [mem_kBruhatCovers_iff, hwu, kBruhatCover_iff_of_bruhatCover (by omega) hlen_cov]
          omega
        simp [hk, hmem]
      · have hnot : w ∉ kBruhatCovers k u := by
          rw [mem_kBruhatCovers_iff, hwu, kBruhatCover_iff_of_bruhatCover (by omega) hlen_cov]
          omega
        simp [hk, hnot]
  have hsupp : (finite_support_lrCoeff_middle (R := ℤ) u w).toFinset =
      {simpleReflection 0, simpleReflection 1} := by
    ext v
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hv
      have hlen_v : coxeterLength v = 1 := by
        have := coxeterLength_eq_add_of_lrCoeff_ne_zero hv
        omega
      obtain ⟨k, rfl⟩ := (coxeterLength_eq_one_iff v).mp hlen_v
      rw [hlr_val] at hv
      have hk : k < 2 := by by_contra hnot; simp [hnot] at hv
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · left; rfl
      · right; rfl
    · rintro (rfl | rfl)
      · simp [hlr_val 0]
      · simp [hlr_val 1]
  have hne01 : simpleReflection 0 ≠ simpleReflection 1 := fun h ↦ by
    have h0 := congrArg (fun x : SymmInf ↦ (x : Equiv.Perm ℕ) 0) h
    simp [coe_simpleReflection, Equiv.swap_apply_def] at h0
  have hcard1 : ∀ k : ℕ, Fintype.card (BruhatChain 1 (simpleReflection k)) = 1 := fun k ↦
    card_bruhatChain_of_length_add_one ((bruhatCover_def _ _).mpr ⟨k, k + 1, Nat.lt_succ_self k,
      by simp [simpleReflection_def], by simp [coxeterLength_simpleReflection]⟩)
  have hrhs : (∑ v ∈ (finite_support_lrCoeff_middle (R := ℤ) u w).toFinset,
      lrCoeff ℤ u v w * (Fintype.card (BruhatChain 1 v) : ℤ)) = 2 := by
    rw [hsupp, Finset.sum_pair hne01, hlr_val 0, hlr_val 1, hcard1 0, hcard1 1]
    norm_num
  refine ⟨hcard_uw, hrhs, ?_⟩
  rw [hcard_uw, hrhs]
  norm_num

end UnlabeledRepairAndErratumThree

end Papers.arxiv_2311_18099
