module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinwon Choi, Jooyeon Park, "The minimal
   spectral radius with given independence number", arXiv:2304.06290,
   https://arxiv.org/abs/2304.06290. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06290.BicyclicExtremal
public import Papers.arxiv_2304_06290.BicyclicStructure
public import Papers.arxiv_2304_06290.Independence

/-!
# Minimizers in `𝔹_n` and `𝔾_{n, ⌈n / 2⌉ - 1}` for `n ≡ 2 (mod 6)`

This module proves the classification of adjacency spectral-radius minimizers among bicyclic
graphs of order `n ≥ 7` and the unique minimizer theorem in
$\mathbb{G}_{n, \lceil n / 2 \rceil - 1}$ for $n \equiv 2 \pmod{6}$ in Jinwon Choi and Jooyeon
Park, *The minimal spectral radius with given independence number* (`arXiv:2304.06290`, standard
Lean axioms):

1. Structural parameter-multiplicity invariance of isomorphic theta graphs
   (`thetaBicyclic_iso_count_eq`, `thetaBicyclic_iso_symm_eq`), edge-count lower bound for
   even-order graphs in $\mathbb{G}_{n, \lceil n / 2 \rceil - 1}$
   (`card_edgeFinset_ge_of_isInG_even`), and monotonicity of independence number under induced
   embeddings (`indepNum_le_of_induced_embedding`).
2. Minimizers in $\mathbb{B}_n$ for $n \ge 7$ (`isMinimizerInB_iff_iso`).
3. Unique minimizer $B(k, k, k)$ in $\mathbb{G}_{n, \lceil n / 2 \rceil - 1}$ for
   $n \equiv 2 \pmod{6}$ (`isMinimizerInG_of_mod_six_eq_two`).

## Source correspondence

Corresponds to `arXiv:2304.06290` (`main.tex`):

* Lemma 3.5 (`\label{b26}`, lines 283–285): `isMinimizerInB_iff_iso`.
* Theorem 4.4 (`\label{n26}`, lines 486–492): `isMinimizerInG_of_mod_six_eq_two`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2304_06290

open SimpleGraph

/-! ### 1. Structural Helpers -/

section StructuralHelpers

/-- Number of degree-`2` vertices whose connected component in the induced subgraph on degree-`2`
vertices has cardinality `c`. -/
private noncomputable def deg2CompCount {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : ℕ) : ℕ := by
  classical
  exact Fintype.card {x : {v : V | G.degree v = 2} //
    Fintype.card {y : {v : V | G.degree v = 2} //
      (G.induce {v : V | G.degree v = 2}).Reachable x y} = c}

private lemma iso_deg2CompCount_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) (c : ℕ) :
    deg2CompCount G₁ c = deg2CompCount G₂ c := by
  classical
  have hdeg : ∀ v : V₁, G₂.degree (e v) = G₁.degree v := fun v ↦ e.degree_eq v
  let eS : {v : V₁ | G₁.degree v = 2} ≃ {w : V₂ | G₂.degree w = 2} :=
    Equiv.subtypeEquiv e.toEquiv (fun v ↦ by simp [hdeg v])
  let eInd : G₁.induce {v : V₁ | G₁.degree v = 2} ≃g G₂.induce {w : V₂ | G₂.degree w = 2} :=
    { toEquiv := eS
      map_rel_iff' := fun {a b} ↦ e.map_rel_iff' }
  have hcomp : ∀ x : {v : V₁ | G₁.degree v = 2},
      Fintype.card {y : {v : V₁ | G₁.degree v = 2} //
        (G₁.induce {v : V₁ | G₁.degree v = 2}).Reachable x y} =
      Fintype.card {y : {w : V₂ | G₂.degree w = 2} //
        (G₂.induce {w : V₂ | G₂.degree w = 2}).Reachable (eInd x) y} := fun x ↦ by
    refine Fintype.card_congr (Equiv.subtypeEquiv eInd.toEquiv fun y ↦ ?_)
    exact ⟨fun h ↦ h.map eInd.toHom, fun h ↦ by
      have h' : (G₁.induce {v : V₁ | G₁.degree v = 2}).Reachable
          (eInd.symm (eInd x)) (eInd.symm (eInd y)) := h.map eInd.symm.toHom
      rwa [eInd.symm_apply_apply, eInd.symm_apply_apply] at h'⟩
  unfold deg2CompCount
  exact Fintype.card_congr (Equiv.subtypeEquiv eInd.toEquiv fun x ↦ by simp [hcomp x])

private lemma deg2CompCount_thetaBicyclic {m p q : ℕ} (h : IsValidThetaParams m p q)
    {c : ℕ} (hc : 1 ≤ c) :
    deg2CompCount (thetaBicyclic m p q) c =
      c * ((if m = c + 1 then 1 else 0) + (if p = c + 1 then 1 else 0) +
        (if q = c + 1 then 1 else 0)) := by
  classical
  let G := thetaBicyclic m p q
  let S : Set _ := {v | G.degree v = 2}
  have hnotInS : ∀ b : Fin 2, Sum.inl b ∉ S := fun b hb ↦ by
    have hdeg : G.degree (Sum.inl b) = 2 := hb
    rw [degree_thetaBicyclic_inl h b] at hdeg
    omega
  let φ : (Σ e : Fin 3, Fin (![m, p, q] e - 1)) ≃ S :=
    { toFun := fun x ↦ ⟨Sum.inr x, degree_thetaBicyclic_inr h x.1 x.2⟩
      invFun := fun v ↦
        match hv : v.1 with
        | Sum.inl b => absurd (hv ▸ v.2) (hnotInS b)
        | Sum.inr x => x
      left_inv := fun _ ↦ rfl
      right_inv := fun v ↦ by
        rcases v with ⟨v, hv⟩
        rcases v with b | x
        · exact absurd hv (hnotInS b)
        · rfl }
  have hreach_mp : ∀ {u v : S}, (G.induce S).Reachable u v → (φ.symm u).1 = (φ.symm v).1 := by
    rintro u v ⟨w⟩
    induction w with
    | nil => rfl
    | @cons a b d hab _ ih =>
      have ha : a = φ (φ.symm a) := (φ.apply_symm_apply a).symm
      have hb : b = φ (φ.symm b) := (φ.apply_symm_apply b).symm
      rw [ha, hb] at hab
      have hab' : (φ.symm a).1 = (φ.symm b).1 :=
        ((thetaBicyclic_adj_inr_inr m p q (φ.symm a) (φ.symm b)).mp hab).1
      exact hab'.trans ih
  have hreach_zero : ∀ (e : Fin 3) (k : ℕ) (hk : k < ![m, p, q] e - 1),
      (G.induce S).Reachable (φ ⟨e, ⟨0, Nat.zero_lt_of_lt hk⟩⟩) (φ ⟨e, ⟨k, hk⟩⟩) := by
    intro e k
    induction k with
    | zero => intro hk; exact Reachable.refl _
    | succ k ih =>
      intro hk
      have hadj : (G.induce S).Adj (φ ⟨e, ⟨k, by omega⟩⟩) (φ ⟨e, ⟨k + 1, hk⟩⟩) := by
        change G.Adj (Sum.inr ⟨e, ⟨k, by omega⟩⟩) (Sum.inr ⟨e, ⟨k + 1, hk⟩⟩)
        rw [thetaBicyclic_adj_inr_inr]
        exact ⟨rfl, Or.inl rfl⟩
      exact (ih (by omega)).trans hadj.reachable
  have hreach_iff : ∀ x y : Σ e : Fin 3, Fin (![m, p, q] e - 1),
      (G.induce S).Reachable (φ x) (φ y) ↔ x.1 = y.1 := fun x y ↦ by
    constructor
    · intro hr; simpa using hreach_mp hr
    · intro hxy
      rcases x with ⟨ex, ⟨ix, hix⟩⟩
      rcases y with ⟨ey, ⟨iy, hiy⟩⟩
      dsimp only at hxy
      subst hxy
      exact (hreach_zero ex ix hix).symm.trans (hreach_zero ex iy hiy)
  have hcard_comp : ∀ x : Σ e : Fin 3, Fin (![m, p, q] e - 1),
      Fintype.card {y : S // (G.induce S).Reachable (φ x) y} = ![m, p, q] x.1 - 1 := fun x ↦ by
    have e1 : {y : S // (G.induce S).Reachable (φ x) y} ≃
        {y : Σ e : Fin 3, Fin (![m, p, q] e - 1) // x.1 = y.1} :=
      Equiv.subtypeEquiv φ.symm (fun y ↦ by
        rw [← hreach_iff x (φ.symm y), φ.apply_symm_apply])
    have e2 : {y : Σ e : Fin 3, Fin (![m, p, q] e - 1) // x.1 = y.1} ≃
        Fin (![m, p, q] x.1 - 1) :=
      { toFun := fun ⟨⟨_, iy⟩, hey⟩ ↦ ⟨iy.1, by dsimp only at hey; rw [hey]; exact iy.2⟩
        invFun := fun i ↦ ⟨⟨x.1, i⟩, rfl⟩
        left_inv := fun ⟨⟨ey, iy⟩, hey⟩ ↦ by
          dsimp only at hey
          subst hey
          rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr (e1.trans e2), Fintype.card_fin]
  have eTop : {x : S // Fintype.card {y : S // (G.induce S).Reachable x y} = c} ≃
      Σ e : Fin 3, {i : Fin (![m, p, q] e - 1) // ![m, p, q] e - 1 = c} :=
    { toFun := fun x ↦ ⟨(φ.symm x.1).1, ⟨(φ.symm x.1).2, by
        have hx := x.2
        rw [← φ.apply_symm_apply x.1, hcard_comp] at hx
        exact hx⟩⟩
      invFun := fun y ↦ ⟨φ ⟨y.1, y.2.1⟩, by rw [hcard_comp]; exact y.2.2⟩
      left_inv := fun x ↦ by ext; simp
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  have hbranch : ∀ e : Fin 3,
      Fintype.card {i : Fin (![m, p, q] e - 1) // ![m, p, q] e - 1 = c} =
        if ![m, p, q] e = c + 1 then c else 0 := fun e ↦ by
    by_cases he : ![m, p, q] e - 1 = c
    · have he' : ![m, p, q] e = c + 1 := by omega
      rw [ite_eq_left_iff.mpr fun hne ↦ (hne he').elim]
      have eSub : {i : Fin (![m, p, q] e - 1) // ![m, p, q] e - 1 = c} ≃
          Fin (![m, p, q] e - 1) :=
        { toFun := Subtype.val
          invFun := fun i ↦ ⟨i, he⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Fintype.card_congr eSub, Fintype.card_fin, he]
    · have he' : ![m, p, q] e ≠ c + 1 := by omega
      rw [ite_eq_right_iff.mpr fun hEq ↦ (he' hEq).elim]
      have : IsEmpty {i : Fin (![m, p, q] e - 1) // ![m, p, q] e - 1 = c} :=
        ⟨fun x ↦ he x.2⟩
      exact Fintype.card_eq_zero
  unfold deg2CompCount
  change Fintype.card {x : S // Fintype.card {y : S // (G.induce S).Reachable x y} = c} = _
  rw [Fintype.card_congr eTop, Fintype.card_sigma]
  rw [Finset.sum_congr rfl fun e _ ↦ hbranch e, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  by_cases hm : m = c + 1 <;> by_cases hp : p = c + 1 <;> by_cases hq : q = c + 1 <;>
    simp [hm, hp, hq] <;> ring

private lemma sum_Icc_ite_eq_one {a N : ℕ} (ha : 1 ≤ a) (haN : a ≤ N) :
    (∑ u ∈ Finset.Icc 2 N, if a = u then (1 : ℕ) else 0) + (if a = 1 then 1 else 0) = 1 := by
  by_cases ha1 : a = 1
  · subst ha1
    have hmem : (1 : ℕ) ∉ Finset.Icc 2 N := by simp
    simp [Finset.sum_ite_eq, hmem]
  · have hmem : a ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨by omega, haN⟩
    simp [Finset.sum_ite_eq, hmem, ha1]

/-- Isomorphic valid theta graphs have the same parameter multiplicities. -/
theorem thetaBicyclic_iso_count_eq {m₁ p₁ q₁ m₂ p₂ q₂ : ℕ}
    (h₁ : IsValidThetaParams m₁ p₁ q₁) (h₂ : IsValidThetaParams m₂ p₂ q₂)
    (e : thetaBicyclic m₁ p₁ q₁ ≃g thetaBicyclic m₂ p₂ q₂) (t : ℕ) :
    (if m₁ = t then 1 else 0) + (if p₁ = t then 1 else 0) + (if q₁ = t then 1 else 0) =
      (if m₂ = t then 1 else 0) + (if p₂ = t then 1 else 0) + (if q₂ = t then 1 else 0) := by
  have hge2 : ∀ u, 2 ≤ u →
      (if m₁ = u then 1 else 0) + (if p₁ = u then 1 else 0) + (if q₁ = u then 1 else 0) =
      (if m₂ = u then 1 else 0) + (if p₂ = u then 1 else 0) + (if q₂ = u then 1 else 0) := by
    intro u hu
    have hc : 1 ≤ u - 1 := by omega
    have hcnt := iso_deg2CompCount_eq e (u - 1)
    rw [deg2CompCount_thetaBicyclic h₁ hc, deg2CompCount_thetaBicyclic h₂ hc] at hcnt
    have hmul := Nat.eq_of_mul_eq_mul_left (by omega : 0 < u - 1) hcnt
    have hu1 : u - 1 + 1 = u := by omega
    rwa [hu1] at hmul
  rw [isValidThetaParams_iff] at h₁ h₂
  by_cases ht2 : 2 ≤ t
  · exact hge2 t ht2
  · by_cases ht0 : t = 0
    · subst ht0; split_ifs <;> omega
    · have ht1 : t = 1 := by omega
      subst ht1
      let N := m₁ + p₁ + q₁ + m₂ + p₂ + q₂
      have hsum :
          ∑ u ∈ Finset.Icc 2 N,
            ((if m₁ = u then 1 else 0) + (if p₁ = u then 1 else 0) +
              (if q₁ = u then 1 else 0)) =
          ∑ u ∈ Finset.Icc 2 N,
            ((if m₂ = u then 1 else 0) + (if p₂ = u then 1 else 0) +
              (if q₂ = u then 1 else 0)) :=
        Finset.sum_congr rfl fun u hu ↦ hge2 u (Finset.mem_Icc.mp hu).1
      simp only [Finset.sum_add_distrib] at hsum
      have hm₁ := sum_Icc_ite_eq_one (a := m₁) (N := N) (by omega) (by omega)
      have hp₁ := sum_Icc_ite_eq_one (a := p₁) (N := N) (by omega) (by omega)
      have hq₁ := sum_Icc_ite_eq_one (a := q₁) (N := N) (by omega) (by omega)
      have hm₂ := sum_Icc_ite_eq_one (a := m₂) (N := N) (by omega) (by omega)
      have hp₂ := sum_Icc_ite_eq_one (a := p₂) (N := N) (by omega) (by omega)
      have hq₂ := sum_Icc_ite_eq_one (a := q₂) (N := N) (by omega) (by omega)
      omega

/-- If a symmetric theta graph `P(m, p, m)` is isomorphic to `P(k, r, k)`, then `m = k` and
`p = r`. -/
theorem thetaBicyclic_iso_symm_eq {m p k r : ℕ}
    (h₁ : IsValidThetaParams m p m) (h₂ : IsValidThetaParams k r k)
    (e : thetaBicyclic m p m ≃g thetaBicyclic k r k) :
    m = k ∧ p = r := by
  have hk := thetaBicyclic_iso_count_eq h₁ h₂ e k
  have hr := thetaBicyclic_iso_count_eq h₁ h₂ e r
  split_ifs at hk hr <;> omega

/-- Every graph in `𝔾_{n, ⌈n / 2⌉ - 1}` of even order `n ≥ 2` has at least `n + 1` edges. -/
theorem card_edgeFinset_ge_of_isInG_even {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (hn : 2 ≤ n) (heven : n % 2 = 0)
    (hG : IsInG G n (⌈(n : ℚ) / 2⌉₊ - 1)) :
    n + 1 ≤ G.edgeFinset.card := by
  classical
  obtain ⟨hConn, hcard, hind⟩ := isInG_iff.mp hG
  have hceil : ⌈(n : ℚ) / 2⌉₊ = n / 2 := by rw [ceil_half_nat_eq]; omega
  obtain ⟨T, hTG, hT⟩ := hConn.exists_isTree_le
  have hTcard : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
  have hle : T.edgeFinset.card ≤ G.edgeFinset.card :=
    Finset.card_le_card (edgeFinset_mono hTG)
  have hge_pred : n ≤ G.edgeFinset.card + 1 := by omega
  by_contra hlt
  push Not at hlt
  have hcases : G.edgeFinset.card + 1 = n ∨ G.edgeFinset.card = n := by omega
  rcases hcases with htree_eq | huni_eq
  · have hTree : G.IsTree := isTree_iff_connected_and_card.mpr ⟨hConn, by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card]
      omega⟩
    have hlb := ceil_half_le_indepNum_of_isTree hTree
    rw [hcard, hind, hceil] at hlb
    omega
  · have hUni : G.IsUnicyclic := isUnicyclic_iff.mpr ⟨hConn, by omega⟩
    have hlb := half_le_indepNum_of_isUnicyclic hUni
    rw [hcard, hind, hceil] at hlb
    omega

/-- An induced graph embedding preserves independence number monotonically. -/
theorem indepNum_le_of_induced_embedding {V W : Type*} [Finite V]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : W ↪ V)
    (hf : ∀ x y, G.Adj (f x) (f y) ↔ H.Adj x y) :
    H.indepNum ≤ G.indepNum := by
  classical
  have : Finite W := Finite.of_injective f f.injective
  obtain ⟨s, hs⟩ := H.exists_isNIndepSet_indepNum
  let t : Finset V := s.map f
  have ht : G.IsIndepSet (t : Set V) := by
    intro u hu v hv hne hadj
    simp only [t, Finset.coe_map, Set.mem_image, Finset.mem_coe] at hu hv
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨y, hy, rfl⟩ := hv
    exact hs.1 hx hy (fun hxy ↦ hne (congrArg f hxy)) ((hf x y).mp hadj)
  rw [← hs.2, ← Finset.card_map f]
  exact ht.card_le_indepNum

end StructuralHelpers

/-! ### 2. Minimizers in `𝔹_n` for `n ≥ 7` -/

section BicyclicMinimizer

/-- For any bicyclic graph `H` of order `n ≥ 7`, the balanced theta graph
`P(k, n + 1 - 2k, k)` (`k = ⌈n / 3⌉`) has spectral radius at most `H.adjSpectralRadius`, with
equality if and only if `H` is isomorphic to `P(k, n + 1 - 2k, k)` or `B(k, n + 1 - 2k, k)`. -/
private lemma adjSpectralRadius_thetaBicyclic_le_of_isInB {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {n : ℕ} (hn : 7 ≤ n) (hH : IsInB H n) :
    let k := ⌈(n : ℚ) / 3⌉₊
    (thetaBicyclic k (n + 1 - 2 * k) k).adjSpectralRadius ≤ H.adjSpectralRadius ∧
      ((thetaBicyclic k (n + 1 - 2 * k) k).adjSpectralRadius = H.adjSpectralRadius ↔
        Nonempty (H ≃g thetaBicyclic k (n + 1 - 2 * k) k) ∨
        Nonempty (H ≃g dumbbellBicyclic k (n + 1 - 2 * k) k)) := by
  classical
  intro k
  have hk_eq : k = (n + 2) / 3 := ceil_third_nat_eq n
  have hk3 : 3 ≤ k := by omega
  have hr2 : 2 ≤ n + 1 - 2 * k := by omega
  have hval_opt : IsValidThetaParams k (n + 1 - 2 * k) k := by
    rw [isValidThetaParams_iff]; omega
  have hPB_opt : (thetaBicyclic k (n + 1 - 2 * k) k).adjSpectralRadius =
      (dumbbellBicyclic k (n + 1 - 2 * k) k).adjSpectralRadius :=
    adjSpectralRadius_thetaBicyclic_eq_dumbbellBicyclic hk3 (by omega)
  have hHbic : H.IsBicyclic := (isInB_iff.mp hH).1
  have hHcard : Fintype.card V = n := (isInB_iff.mp hH).2
  have hHconn : H.Connected := (isBicyclic_iff.mp hHbic).1
  suffices hmain :
      (thetaBicyclic k (n + 1 - 2 * k) k).adjSpectralRadius ≤ H.adjSpectralRadius ∧
        ((thetaBicyclic k (n + 1 - 2 * k) k).adjSpectralRadius = H.adjSpectralRadius →
          Nonempty (H ≃g thetaBicyclic k (n + 1 - 2 * k) k) ∨
          Nonempty (H ≃g dumbbellBicyclic k (n + 1 - 2 * k) k)) by
    refine ⟨hmain.1, ⟨hmain.2, fun hdisj ↦ ?_⟩⟩
    rcases hdisj with hP | hB
    · obtain ⟨e⟩ := hP
      exact e.adjSpectralRadius_eq.symm
    · obtain ⟨e⟩ := hB
      exact hPB_opt.trans e.adjSpectralRadius_eq.symm
  obtain ⟨S, _instS, hSconn, hSbic, hSmin⟩ := exists_twoCore_bicyclic hHbic
  have hsub_K : ContainsSubgraph H (H.induce S) :=
    containsSubgraph_iff.mpr ⟨Function.Embedding.subtype _, by
      intro u v huv
      obtain ⟨_, a, b, hab, rfl, rfl⟩ := huv
      exact hab⟩
  rcases bicyclic_twoCore_classification hSconn hSbic hSmin with
    ⟨m, q, hm, hq, ⟨eK⟩⟩ | ⟨m, p, q, hval, ⟨eK⟩⟩ | ⟨m, p, q, hm, hp, hq, ⟨eK⟩⟩
  · -- Case 1: 2-core isomorphic to `C(m, q)` — always strictly larger spectral radius.
    have hsub_C : ContainsSubgraph H (coalescedCycles m q) :=
      (iso_containsSubgraph_iff_right eK).mp hsub_K
    have hcard_le : m + q - 1 ≤ n := by
      have hc := hsub_C.card_le
      rw [card_verts_fin1_chain2 (by omega) (by omega), hHcard] at hc
      exact hc
    let q' := n + 1 - m
    have hq_le : q ≤ q' := by omega
    have hq'3 : 3 ≤ q' := by omega
    have hle_C : (coalescedCycles m q').adjSpectralRadius ≤ H.adjSpectralRadius :=
      (adjSpectralRadius_coalescedCycles_le_of_le hm hq le_rfl hq_le).trans
        (adjSpectralRadius_le_of_containsSubgraph hsub_C)
    have hlt : (thetaBicyclic k (n + 1 - 2 * k) k).adjSpectralRadius < H.adjSpectralRadius := by
      by_cases heven : n % 2 = 0
      · let r := n / 2
        have hr4 : 4 ≤ r := by omega
        have hsp := (adjSpectralRadius_coalescedCycles_le_of_spread_le hm hq'3
          (by omega : 3 ≤ r + 1) (by omega : 3 ≤ r) (by omega) (by omega)).1
        have hBC := adjSpectralRadius_dumbbellBicyclic_lt_coalescedCycles (m := r) (p := 1) (q := r)
          le_rfl (by omega) le_rfl
        have hPB := adjSpectralRadius_thetaBicyclic_eq_dumbbellBicyclic (m := r) (p := 1)
          (by omega) le_rfl
        have hval_r : IsValidThetaParams r 1 r := by rw [isValidThetaParams_iff]; omega
        have hbal := (adjSpectralRadius_thetaBicyclic_ge_balanced hval_r (by omega)).1
        have hsum_r : r + 1 + r - 1 = n := by omega
        rw [hsum_r] at hbal
        linarith
      · let r := (n + 1) / 2
        have hr4 : 4 ≤ r := by omega
        have hsp := (adjSpectralRadius_coalescedCycles_le_of_spread_le hm hq'3
          (by omega : 3 ≤ r) (by omega : 3 ≤ r) (by omega) (by omega)).1
        have hPC := adjSpectralRadius_thetaBicyclic_lt_coalescedCycles_diag hr4
        have hval_r : IsValidThetaParams (r - 1) 2 (r - 1) := by
          rw [isValidThetaParams_iff]; omega
        have hbal := (adjSpectralRadius_thetaBicyclic_ge_balanced hval_r (by omega)).1
        have hsum_r : (r - 1) + 2 + (r - 1) - 1 = n := by omega
        rw [hsum_r] at hbal
        linarith
    exact ⟨hlt.le, fun heq ↦ (hlt.ne heq).elim⟩
  · -- Case 2: 2-core isomorphic to `P(m, p, q)`.
    have hsub_P : ContainsSubgraph H (thetaBicyclic m p q) :=
      (iso_containsSubgraph_iff_right eK).mp hsub_K
    have hcard_le : m + p + q - 1 ≤ n := by
      have hc := hsub_P.card_le
      rw [hval.card_verts, hHcard] at hc
      exact hc
    by_cases hlt_n : m + p + q - 1 < n
    · let m' := m + (n - (m + p + q - 1))
      have hval_raw := isValidThetaParams_iff.mp hval
      have hval' : IsValidThetaParams m' p q := by
        rw [isValidThetaParams_iff]; omega
      have hsub_lt : (thetaBicyclic m' p q).adjSpectralRadius <
          (thetaBicyclic m p q).adjSpectralRadius :=
        adjSpectralRadius_thetaBicyclic_lt_of_le hval (by omega) le_rfl le_rfl (by
          intro hEq
          simp only [Prod.mk.injEq] at hEq
          omega)
      have hsum' : m' + p + q - 1 = n := by omega
      have hbal := (adjSpectralRadius_thetaBicyclic_ge_balanced hval' (by omega)).1
      rw [hsum'] at hbal
      have hle_H := adjSpectralRadius_le_of_containsSubgraph hsub_P
      have hlt : (thetaBicyclic k (n + 1 - 2 * k) k).adjSpectralRadius < H.adjSpectralRadius :=
        lt_of_le_of_lt hbal (lt_of_lt_of_le hsub_lt hle_H)
      exact ⟨hlt.le, fun heq ↦ (hlt.ne heq).elim⟩
    · have hsum_eq : m + p + q - 1 = n := by omega
      have hbal := adjSpectralRadius_thetaBicyclic_ge_balanced hval (by omega)
      rw [hsum_eq] at hbal
      have hle_H := adjSpectralRadius_le_of_containsSubgraph hsub_P
      refine ⟨hbal.1.trans hle_H, fun heq ↦ Or.inl ?_⟩
      have heq_bal : (thetaBicyclic k (n + 1 - 2 * k) k).adjSpectralRadius =
          (thetaBicyclic m p q).adjSpectralRadius := le_antisymm hbal.1 (heq.symm ▸ hle_H)
      have heq_H : H.adjSpectralRadius = (thetaBicyclic m p q).adjSpectralRadius :=
        le_antisymm (heq.symm ▸ hbal.1) hle_H
      obtain ⟨e₁⟩ := (adjSpectralRadius_eq_iff_iso_of_containsSubgraph hHconn hsub_P).mp heq_H
      obtain ⟨e₂⟩ := hbal.2.mp heq_bal
      exact ⟨e₁.trans e₂⟩
  · -- Case 3: 2-core isomorphic to `B(m, p, q)`.
    have hsub_B : ContainsSubgraph H (dumbbellBicyclic m p q) :=
      (iso_containsSubgraph_iff_right eK).mp hsub_K
    have hcard_le : m + p + q - 1 ≤ n := by
      have hc := hsub_B.card_le
      rw [card_verts_fin2_chain3 (by omega) hp (by omega), hHcard] at hc
      exact hc
    by_cases hlt_n : m + p + q - 1 < n
    · let m' := m + (n - (m + p + q - 1))
      have hsub_lt : (dumbbellBicyclic m' p q).adjSpectralRadius <
          (dumbbellBicyclic m p q).adjSpectralRadius :=
        adjSpectralRadius_dumbbellBicyclic_lt_of_le hm hp hq (by omega) le_rfl le_rfl (by
          intro hEq
          simp only [Prod.mk.injEq] at hEq
          omega)
      have hPB_le : (thetaBicyclic m' p q).adjSpectralRadius ≤
          (dumbbellBicyclic m' p q).adjSpectralRadius := by
        by_cases hmq : m' = q
        · exact hmq ▸ (adjSpectralRadius_thetaBicyclic_eq_dumbbellBicyclic (by omega) hp).le
        · exact (adjSpectralRadius_thetaBicyclic_lt_dumbbellBicyclic_of_ne
            (by omega) hp hq hmq).le
      have hval' : IsValidThetaParams m' p q := by rw [isValidThetaParams_iff]; omega
      have hsum' : m' + p + q - 1 = n := by omega
      have hbal := (adjSpectralRadius_thetaBicyclic_ge_balanced hval' (by omega)).1
      rw [hsum'] at hbal
      have hle_H := adjSpectralRadius_le_of_containsSubgraph hsub_B
      have hlt : (thetaBicyclic k (n + 1 - 2 * k) k).adjSpectralRadius < H.adjSpectralRadius :=
        lt_of_le_of_lt (hbal.trans hPB_le) (lt_of_lt_of_le hsub_lt hle_H)
      exact ⟨hlt.le, fun heq ↦ (hlt.ne heq).elim⟩
    · have hsum_eq : m + p + q - 1 = n := by omega
      by_cases hmq : m = q
      · rcases hmq with rfl
        have hval : IsValidThetaParams m p m := by rw [isValidThetaParams_iff]; omega
        have hbal := adjSpectralRadius_thetaBicyclic_ge_balanced hval (by omega)
        rw [hsum_eq] at hbal
        have hle_H := adjSpectralRadius_le_of_containsSubgraph hsub_B
        have hPB := adjSpectralRadius_thetaBicyclic_eq_dumbbellBicyclic hm hp
        have hle_tot : (thetaBicyclic k (n + 1 - 2 * k) k).adjSpectralRadius ≤
            H.adjSpectralRadius := (hbal.1.trans_eq hPB).trans hle_H
        refine ⟨hle_tot, fun heq ↦ Or.inr ?_⟩
        have heq_bal : (thetaBicyclic k (n + 1 - 2 * k) k).adjSpectralRadius =
            (thetaBicyclic m p m).adjSpectralRadius :=
          le_antisymm hbal.1 (hPB.symm ▸ heq.symm ▸ hle_H)
        have heq_H : H.adjSpectralRadius = (dumbbellBicyclic m p m).adjSpectralRadius :=
          le_antisymm (heq.symm ▸ hbal.1.trans_eq hPB) hle_H
        obtain ⟨e₁⟩ := (adjSpectralRadius_eq_iff_iso_of_containsSubgraph hHconn hsub_B).mp heq_H
        obtain ⟨e₂⟩ := hbal.2.mp heq_bal
        obtain ⟨hmk, hpr⟩ := thetaBicyclic_iso_symm_eq hval hval_opt e₂
        rw [hmk, hpr] at e₁
        exact ⟨e₁⟩
      · have hval : IsValidThetaParams m p q := by rw [isValidThetaParams_iff]; omega
        have hbal := (adjSpectralRadius_thetaBicyclic_ge_balanced hval (by omega)).1
        rw [hsum_eq] at hbal
        have hle_H := adjSpectralRadius_le_of_containsSubgraph hsub_B
        have hPB_lt := adjSpectralRadius_thetaBicyclic_lt_dumbbellBicyclic_of_ne hm hp hq hmq
        have hlt : (thetaBicyclic k (n + 1 - 2 * k) k).adjSpectralRadius < H.adjSpectralRadius :=
          lt_of_le_of_lt hbal (lt_of_lt_of_le hPB_lt hle_H)
        exact ⟨hlt.le, fun heq ↦ (hlt.ne heq).elim⟩

/-- For `n ≥ 7`, the adjacency spectral-radius minimizers in the class `𝔹_n` of bicyclic graphs of
order `n` are precisely the graphs isomorphic to `P(k, n + 1 - 2k, k)` or `B(k, n + 1 - 2k, k)`,
where `k = ⌈n / 3⌉`. -/
theorem isMinimizerInB_iff_iso {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n : ℕ} (hn : 7 ≤ n) :
    let k := ⌈(n : ℚ) / 3⌉₊
    IsMinimizerInB G n ↔
      Nonempty (G ≃g thetaBicyclic k (n + 1 - 2 * k) k) ∨
      Nonempty (G ≃g dumbbellBicyclic k (n + 1 - 2 * k) k) := by
  intro k
  have hk_eq : k = (n + 2) / 3 := ceil_third_nat_eq n
  have hk3 : 3 ≤ k := by omega
  have hr1 : 1 ≤ n + 1 - 2 * k := by omega
  have hval_opt : IsValidThetaParams k (n + 1 - 2 * k) k := by
    rw [isValidThetaParams_iff]; omega
  have hsum_opt : k + (n + 1 - 2 * k) + k - 1 = n := by omega
  have hP_inB : IsInB (thetaBicyclic k (n + 1 - 2 * k) k) n := by
    simpa [hsum_opt] using isInB_thetaBicyclic hval_opt
  have hB_inB : IsInB (dumbbellBicyclic k (n + 1 - 2 * k) k) n := by
    simpa [hsum_opt] using isInB_dumbbellBicyclic hk3 hr1 hk3
  have hPB_opt : (thetaBicyclic k (n + 1 - 2 * k) k).adjSpectralRadius =
      (dumbbellBicyclic k (n + 1 - 2 * k) k).adjSpectralRadius :=
    adjSpectralRadius_thetaBicyclic_eq_dumbbellBicyclic hk3 hr1
  constructor
  · intro hmin
    have hlb := adjSpectralRadius_thetaBicyclic_le_of_isInB hn hmin.isInB
    have hub : G.adjSpectralRadius ≤ (thetaBicyclic k (n + 1 - 2 * k) k).adjSpectralRadius :=
      hmin.adjSpectralRadius_le hP_inB
    exact hlb.2.mp (le_antisymm hlb.1 hub)
  · intro hdisj
    have hP_min : IsMinimizerInB (thetaBicyclic k (n + 1 - 2 * k) k) n :=
      isMinimizerInB_of_forall hP_inB fun H _ hH ↦
        (adjSpectralRadius_thetaBicyclic_le_of_isInB hn hH).1
    have hB_min : IsMinimizerInB (dumbbellBicyclic k (n + 1 - 2 * k) k) n :=
      isMinimizerInB_of_forall hB_inB fun H _ hH ↦
        hPB_opt ▸ (adjSpectralRadius_thetaBicyclic_le_of_isInB hn hH).1
    rcases hdisj with hP | hB
    · obtain ⟨e⟩ := hP
      exact (iso_isMinimizerInB_iff e).mpr hP_min
    · obtain ⟨e⟩ := hB
      exact (iso_isMinimizerInB_iff e).mpr hB_min

end BicyclicMinimizer

/-! ### 3. Unique Minimizer for `n ≡ 2 (mod 6)` -/

section ModSixEqTwo

private lemma adjSpectralRadius_dumbbell_le_of_isInG_mod2 {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {n : ℕ} (hn : 7 ≤ n) (hmod : n % 6 = 2)
    (hH : IsInG H n (⌈(n : ℚ) / 2⌉₊ - 1)) :
    let k := ⌈(n : ℚ) / 3⌉₊
    (dumbbellBicyclic k k k).adjSpectralRadius ≤ H.adjSpectralRadius ∧
      ((dumbbellBicyclic k k k).adjSpectralRadius = H.adjSpectralRadius →
        Nonempty (H ≃g dumbbellBicyclic k k k)) := by
  intro k
  obtain ⟨hk_odd, hn1, hneq⟩ := odd_ceil_third_and_eq_of_mod_six_eq_two hmod
  have hk3 : 3 ≤ k := by omega
  have hr_eq : n + 1 - 2 * k = k := by omega
  have hsum : k + k + k - 1 = n := by omega
  have hval : IsValidThetaParams k k k := by rw [isValidThetaParams_iff]; omega
  have hP_not_inG : ¬ IsInG (thetaBicyclic k k k) n (⌈(n : ℚ) / 2⌉₊ - 1) := by
    intro hP
    have hind := (isInG_iff.mp hP).2.2
    rw [indepNum_thetaBicyclic hval, hsum] at hind
    have hnot_even : ¬ Even k := Nat.not_even_iff_odd.mpr hk_odd
    have hcond : ¬ ((Odd k ∧ Odd k ∧ Even k) ∨ (Odd k ∧ Even k ∧ Odd k) ∨
        (Even k ∧ Odd k ∧ Odd k)) := by tauto
    rw [ite_eq_right_iff.mpr fun h ↦ (hcond h).elim, ceil_half_nat_eq] at hind
    omega
  have hB_minB : IsMinimizerInB (dumbbellBicyclic k k k) n := by
    refine (isMinimizerInB_iff_iso (G := dumbbellBicyclic k k k) hn).mpr (Or.inr ?_)
    rw [hr_eq]
    exact ⟨Iso.refl⟩
  have hHconn : H.Connected := (isInG_iff.mp hH).1
  have hHcard : Fintype.card W = n := (isInG_iff.mp hH).2.1
  have hEdges : Fintype.card W + 1 ≤ H.edgeFinset.card := by
    rw [hHcard]
    exact card_edgeFinset_ge_of_isInG_even (by omega) (by omega) hH
  obtain ⟨H', instH', hH'le, hH'inB⟩ := exists_spanning_isInB_le hHconn hEdges
  rw [hHcard] at hH'inB
  have hH'conn : H'.Connected := (isBicyclic_iff.mp (isInB_iff.mp hH'inB).1).1
  have hle1 : (dumbbellBicyclic k k k).adjSpectralRadius ≤ H'.adjSpectralRadius :=
    hB_minB.adjSpectralRadius_le hH'inB
  have hle2 : H'.adjSpectralRadius ≤ H.adjSpectralRadius := adjSpectralRadius_mono hH'le
  refine ⟨hle1.trans hle2, fun heq ↦ ?_⟩
  have heq_H' : H'.adjSpectralRadius = H.adjSpectralRadius :=
    le_antisymm hle2 (heq.symm.trans_le hle1)
  have hEq_graph : H' = H :=
    (hH'conn.adjSpectralRadius_eq_iff_eq_of_le_left hH'le).mp heq_H'
  have hH'_minB : IsMinimizerInB H' n := isMinimizerInB_of_forall hH'inB fun K _ hK ↦
    (heq_H'.trans heq.symm).trans_le (hB_minB.adjSpectralRadius_le hK)
  rcases (isMinimizerInB_iff_iso hn).mp hH'_minB with hP | hB
  · obtain ⟨eP⟩ := hP
    rw [hr_eq] at eP
    rw [hEq_graph] at eP
    exact absurd ((iso_isInG_iff eP).mp hH) hP_not_inG
  · obtain ⟨eB⟩ := hB
    rw [hr_eq] at eB
    rw [hEq_graph] at eB
    exact ⟨eB⟩

/-- When `n ≡ 2 (mod 6)` and `n ≥ 7`, the unique spectral-radius minimizer in
`𝔾_{n, ⌈n / 2⌉ - 1}` is isomorphic to `B(k, k, k)`, where `k = ⌈n / 3⌉`. -/
theorem isMinimizerInG_of_mod_six_eq_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (hn : 7 ≤ n) (hmod : n % 6 = 2) :
    let k := ⌈(n : ℚ) / 3⌉₊
    IsMinimizerInG G n (⌈(n : ℚ) / 2⌉₊ - 1) ↔ Nonempty (G ≃g dumbbellBicyclic k k k) := by
  intro k
  obtain ⟨hk_odd, hn1, hneq⟩ := odd_ceil_third_and_eq_of_mod_six_eq_two hmod
  have hk3 : 3 ≤ k := by omega
  have hsum : k + k + k - 1 = n := by omega
  have hB_inG : IsInG (dumbbellBicyclic k k k) n (⌈(n : ℚ) / 2⌉₊ - 1) := by
    rw [isInG_iff]
    refine ⟨connected_dumbbellBicyclic hk3 (by omega) hk3, ?_, ?_⟩
    · rw [card_verts_fin2_chain3 (by omega) (by omega) (by omega), hsum]
    · rw [indepNum_dumbbellBicyclic hk3 (by omega) hk3, hsum,
        ite_eq_left_iff.mpr fun hno ↦ (hno (Or.inl ⟨hk_odd, hk_odd⟩)).elim]
  have hB_minG : IsMinimizerInG (dumbbellBicyclic k k k) n (⌈(n : ℚ) / 2⌉₊ - 1) :=
    isMinimizerInG_of_forall hB_inG fun H _ hH ↦
      (adjSpectralRadius_dumbbell_le_of_isInG_mod2 hn hmod hH).1
  constructor
  · intro hmin
    have h := adjSpectralRadius_dumbbell_le_of_isInG_mod2 hn hmod hmin.isInG
    exact h.2 (le_antisymm h.1 (hmin.adjSpectralRadius_le hB_inG))
  · rintro ⟨e⟩
    exact (iso_isMinimizerInG_iff e).mpr hB_minG

end ModSixEqTwo

end Papers.arxiv_2304_06290
