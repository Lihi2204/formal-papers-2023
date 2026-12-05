module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Robin Simoens, Sjanne
   Zeijlemaker, "On the diameter and zero forcing number of some graph classes in the Johnson,
   Grassmann and Hamming association scheme", arXiv:2302.07757,
   https://arxiv.org/abs/2302.07757. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07757.Defs

import Papers.arxiv_2302_07757.JohnsonConnectivity
import Papers.arxiv_2302_07757.Preliminaries

/-!
# Zero Forcing Numbers of Generalized Johnson and Johnson Graphs

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
generalized Johnson and Johnson zero forcing results in Subsection 4.1
of `arXiv:2302.07757` (*On the diameter and zero forcing number of some graph classes in the
Johnson, Grassmann and Hamming association scheme*):

1. `zeroForcing_genJohnsonGraph`: upper bound
   $Z(J_S(n,k)) \le \binom{n}{k} - \binom{n - 2(k - s)}{s}$ for $S \subseteq \{0, \dots, k-1\}$
   nonempty, $s = \min(S)$, $n \ge 2k - s$; the full chain
   $Z(J_S(n,k)) \le Z_t(J_S(n,k)) \le Z_c(J_S(n,k)) \le \binom{n}{k} - \binom{n - 2(k - s)}{s}$
   under the sharp condition $S \ne \{0\} \lor n \ge 2k + 1$; and equality throughout when
   $S = \{s, \dots, k-1\}$.
2. `zeroForcing_johnsonGraph` (Corollary 9):
   $Z(J(n,k)) = Z_t(J(n,k)) = Z_c(J(n,k)) = \binom{n}{k} - \binom{n - 2}{k - 1}$ for $k \ge 1$,
   $n \ge 2k$, and $n \ge 3$.
3. `zeroForcing_johnsonGraph_two_one` and `zeroForcing_genJohnsonGraph_errata_kneser`: boundary
   erratum witnesses at $(n, k, S) = (2, 1, \{0\})$ and $(4, 2, \{0\})$.

## Main declarations

- `Papers.arxiv_2302_07757.zeroForcing_genJohnsonGraph`
- `Papers.arxiv_2302_07757.zeroForcing_johnsonGraph`
- `Papers.arxiv_2302_07757.zeroForcing_johnsonGraph_two_one`
- `Papers.arxiv_2302_07757.zeroForcing_genJohnsonGraph_errata_kneser`

## Source correspondence

- `main.tex`, Subsection 4.1 (: Theorem
  , lines 496–514; Corollary 9, lines 516–520).

## Formalization Notes

- In Theorem  (line 497) and its Corollary (line 518), when $S = \{0\}$ and
  $n = 2k$, $J_{\{0\}}(2k, k) = K(2k, k)$ is a matching of $\frac{1}{2}\binom{2k}{k}$ disjoint
  edges: for $(n, k, S) = (2, 1, \{0\})$ ($J(2, 1) \cong K_2$), $Z(K_2) = Z_c(K_2) = 1 < 2 =
  Z_t(K_2)$, and for $(n, k, S) = (4, 2, \{0\})$, $K(4, 2) \cong 3K_2$ is disconnected with
  $Z_t(K(4, 2)) = 6 > 5$ (`zeroForcing_johnsonGraph_two_one`,
  `zeroForcing_genJohnsonGraph_errata_kneser`). Hence the $Z_t, Z_c$ bounds carry the sharp
  hypothesis `S ≠ {0} ∨ 2 * k + 1 ≤ n`, and `zeroForcing_johnsonGraph` carries `3 ≤ n`.
-/

public section

namespace Papers.arxiv_2302_07757

open SimpleGraph

/-! ### Generalized Johnson Graphs and Johnson Graphs -/

section GenJohnsonTheorem

/-- **Theorem `th:genJohnson`**: for `S ⊆ {0, ..., k - 1}` nonempty with `s = min(S)` and
`n ≥ 2k - s`, `Z(J_S(n, k)) ≤ \binom{n}{k} - \binom{n - 2(k - s)}{s}`. Under the sharp condition
`S ≠ {0} ∨ 2 * k + 1 ≤ n`,
`Z(J_S(n, k)) ≤ Z_t(J_S(n, k)) ≤ Z_c(J_S(n, k)) ≤ \binom{n}{k} - \binom{n - 2(k - s)}{s}`,
and if `S = {s, ..., k - 1}`, equality holds. -/
theorem zeroForcing_genJohnsonGraph {n k : ℕ} {S : Finset ℕ}
    (hS_sub : S ⊆ Finset.range k) (hS_ne : S.Nonempty)
    (hn : 2 * k - S.min' hS_ne ≤ n) :
    let s := S.min' hS_ne
    let G := genJohnsonGraph n k S
    let bound := n.choose k - (n - 2 * (k - s)).choose s
    G.zeroForcingNumber ≤ bound ∧
      ((S ≠ {0} ∨ 2 * k + 1 ≤ n) →
        G.zeroForcingNumber ≤ totalZeroForcingNumber G ∧
          totalZeroForcingNumber G ≤ connectedZeroForcingNumber G ∧
          connectedZeroForcingNumber G ≤ bound) ∧
      (S = Finset.Ico s k →
        G.zeroForcingNumber = bound ∧
          ((S ≠ {0} ∨ 2 * k + 1 ≤ n) →
            totalZeroForcingNumber G = bound ∧ connectedZeroForcingNumber G = bound)) := by
  intro s G bound
  have hs_mem : s ∈ S := Finset.min'_mem S hS_ne
  have hs_lt : s < k := Finset.mem_range.mp (hS_sub hs_mem)
  have hn2 : 2 * (k - s) ≤ n := by omega
  let W := genJohnsonWhite n k s
  let B : Set {v : Finset (Fin n) // v.card = k} := (W : Set _)ᶜ
  have hBzf : G.IsZeroForcingSet B := genJohnsonWhite_isZeroForcingSet hS_sub hS_ne hn
  have hBcard : B.ncard = bound := by
    rw [Set.ncard_compl, Set.ncard_coe_finset, Nat.card_eq_fintype_card,
      card_genJohnsonGraph_vert, card_genJohnsonWhite hs_lt.le hn2]
  have hZ_le : G.zeroForcingNumber ≤ bound :=
    hBcard ▸ G.zeroForcingNumber_le_of_isZeroForcingSet hBzf
  have hchain : (S ≠ {0} ∨ 2 * k + 1 ≤ n) →
      G.zeroForcingNumber ≤ totalZeroForcingNumber G ∧
        totalZeroForcingNumber G ≤ connectedZeroForcingNumber G ∧
        connectedZeroForcingNumber G ≤ bound := by
    intro hcond
    have hdeg : ∀ v, ∃ w₁ w₂, w₁ ≠ w₂ ∧ G.Adj v w₁ ∧ G.Adj v w₂ :=
      genJohnsonGraph_deg_ge_two hS_sub hS_ne hn hcond
    have hnoiso : ∀ v, ∃ w, G.Adj v w := fun v ↦ let ⟨w, _, _, h, _⟩ := hdeg v; ⟨w, h⟩
    have hBconn : (G.induce B).Connected := genJohnsonB_induce_connected hS_sub hS_ne hn hcond
    have hBne : B.Nonempty := let ⟨⟨b, hb⟩⟩ := hBconn.nonempty; ⟨b, hb⟩
    have : Nonempty {v : Finset (Fin n) // v.card = k} := let ⟨b, _⟩ := hBne; ⟨b⟩
    have hGconn : G.Connected :=
      connected_of_isZeroForcingSet_of_induce_connected hBne hBzf hBconn
    have hge2 : ∀ C, IsConnectedZeroForcingSet G C → 2 ≤ C.ncard := fun C hC ↦
      two_le_ncard_of_isZeroForcingSet_of_deg_ge_two hdeg C
        ((isConnectedZeroForcingSet_iff G C).mp hC).1
    exact ⟨zeroForcingNumber_le_totalZeroForcingNumber hnoiso,
      totalZeroForcingNumber_le_connectedZeroForcingNumber hGconn hge2,
      hBcard ▸ connectedZeroForcingNumber_le_of_isConnectedZeroForcingSet
        ((isConnectedZeroForcingSet_iff G B).mpr ⟨hBzf, hBconn⟩)⟩
  have heq_Ico : S = Finset.Ico s k →
      G.zeroForcingNumber = bound ∧
        ((S ≠ {0} ∨ 2 * k + 1 ≤ n) →
          totalZeroForcingNumber G = bound ∧ connectedZeroForcingNumber G = bound) := by
    intro hSIco
    obtain ⟨seq, hseq, hseq_len⟩ := G.exists_isGrundySeq_length_eq
    let m := seq.length
    have hchoose_w : ∀ i : Fin m,
        ∃ w : {v : Finset (Fin n) // v.card = k}, w ∈ G.grundyFootprint seq i :=
      fun i ↦ hseq i
    let X : Fin m → Finset (Fin n) := fun i ↦ (seq[i]).1
    let w : Fin m → {v : Finset (Fin n) // v.card = k} := fun i ↦ (hchoose_w i).choose
    let Y : Fin m → Finset (Fin n) := fun i ↦ Finset.univ \ (w i).1
    have hw_spec : ∀ i : Fin m, w i ∈ G.grundyFootprint seq i :=
      fun i ↦ (hchoose_w i).choose_spec
    have hXcard : ∀ i, (X i).card = k := fun i ↦ (seq[i]).2
    have hYcard : ∀ i, (Y i).card = n - k := fun i ↦ by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        (w i).2]
    have hXY_eq : ∀ i j : Fin m,
        (X i ∩ Y j).card = k - (X i ∩ (w j).1).card := by
      intro i j
      have hss : X i ∩ Y j = X i \ (X i ∩ (w j).1) := by
        ext x
        simp only [Y, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
        tauto
      rw [hss, Finset.card_sdiff_of_subset Finset.inter_subset_left, hXcard i]
    have hdiag : ∀ i : Fin m, (X i ∩ Y i).card ≤ k - s := by
      intro i
      rw [hXY_eq i i]
      have hmem := (G.mem_grundyFootprint_iff seq i (w i)).mp (hw_spec i)
      rcases (G.mem_closedNeighborSet _ _).mp hmem.1 with heq | hadj
      · have hwi : (w i).1 = X i := congrArg Subtype.val heq
        rw [hwi, Finset.inter_self, hXcard i]
        omega
      · have hadj' := ((genJohnsonGraph_adj _ _).mp hadj).2
        rw [hSIco, Finset.mem_Ico] at hadj'
        change s ≤ ((X i) ∩ (w i).1).card ∧ ((X i) ∩ (w i).1).card < k at hadj'
        omega
    have hoff : ∀ i j : Fin m, i < j → (k - s) + 1 ≤ (X i ∩ Y j).card := by
      intro i j hij
      rw [hXY_eq i j]
      have hmem := (G.mem_grundyFootprint_iff seq j (w j)).mp (hw_spec j)
      have hnot := hmem.2 i hij
      rw [G.mem_closedNeighborSet, not_or] at hnot
      have hne : seq[i] ≠ w j := fun h ↦ hnot.1 h.symm
      have hnadj : ¬ G.Adj seq[i] (w j) := hnot.2
      have hnotS : (X i ∩ (w j).1).card ∉ S := fun hm ↦ hnadj ⟨hne, hm⟩
      rw [hSIco, Finset.mem_Ico, not_and] at hnotS
      have hlt_k : (X i ∩ (w j).1).card < k := by
        have hss : X i ∩ (w j).1 ⊂ X i :=
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun heq ↦ hne <| by
            have hsub : X i ⊆ (w j).1 := heq ▸ Finset.inter_subset_right
            exact Subtype.ext <| Finset.eq_of_subset_of_card_le hsub (by rw [hXcard i, (w j).2])⟩
        simpa [hXcard i] using Finset.card_lt_card hss
      have hlt_s : (X i ∩ (w j).1).card < s := by
        by_contra hge
        exact hnotS (Nat.not_lt.mp hge) hlt_k
      omega
    have hm_le : G.grundyDominationNumber ≤ (n - 2 * (k - s)).choose s := by
      have hsb := skew_bollobas_finset (r := k) (s := n - k) (t := k - s) (m := m)
        (by omega) (by omega) hXcard hYcard hdiag hoff
      have h1 : k + (n - k) - 2 * (k - s) = n - 2 * (k - s) := by omega
      have h2 : k - (k - s) = s := by omega
      rw [h1, h2] at hsb
      exact hseq_len ▸ hsb
    have hgrundy := (grundy_bounds_zeroForcingNumber G).1
    rw [card_genJohnsonGraph_vert] at hgrundy
    have hZ_ge : bound ≤ G.zeroForcingNumber := by
      change n.choose k - (n - 2 * (k - s)).choose s ≤ G.zeroForcingNumber
      omega
    have hZ_eq : G.zeroForcingNumber = bound := le_antisymm hZ_le hZ_ge
    refine ⟨hZ_eq, fun hcond ↦ ?_⟩
    obtain ⟨hzt, htc, hcb⟩ := hchain hcond
    exact ⟨by omega, by omega⟩
  exact ⟨hZ_le, hchain, heq_Ico⟩

/-- **Erratum witness for `th:genJohnson` (and Corollary 9) at `(n, k, S) = (2, 1, {0})`**:
$J(2, 1) = J_{\{0\}}(2, 1) \cong K_2$ has $Z(K_2) = Z_c(K_2) = 1$ whereas $Z_t(K_2) = 2$. -/
theorem zeroForcing_johnsonGraph_two_one :
    let G := SimpleGraph.johnsonGraph (Fin 2) 1
    G = genJohnsonGraph 2 1 {0} ∧
      G.zeroForcingNumber = 1 ∧ connectedZeroForcingNumber G = 1 ∧
      totalZeroForcingNumber G = 2 ∧
      2 > (2).choose 1 - (2 - 2 * (1 - 0)).choose 0 := by
  have hG : SimpleGraph.johnsonGraph (Fin 2) 1 = genJohnsonGraph 2 1 {0} :=
    (genJohnsonGraph_singleton_pred_eq_johnsonGraph 2 le_rfl).symm
  let G := SimpleGraph.johnsonGraph (Fin 2) 1
  let v₀ : {s : Finset (Fin 2) // s.card = 1} := ⟨{0}, Finset.card_singleton 0⟩
  let v₁ : {s : Finset (Fin 2) // s.card = 1} := ⟨{1}, Finset.card_singleton 1⟩
  have hcard : Fintype.card {s : Finset (Fin 2) // s.card = 1} = 2 := by simp
  have hv₀₁ : v₀ ≠ v₁ := by decide
  have hadj : G.Adj v₀ v₁ := by rw [SimpleGraph.johnsonGraph_adj]; decide
  have hcases : ∀ z : {s : Finset (Fin 2) // s.card = 1}, z = v₀ ∨ z = v₁ := fun z ↦ by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp z.2
    fin_cases a <;> [exact Or.inl (Subtype.ext ha); exact Or.inr (Subtype.ext ha)]
  have hzf0 : G.IsZeroForcingSet ({v₀} : Set _) := by
    refine G.isZeroForcingSet_of_isForcingSeq (L := [(v₀, v₁)]) ?_ ?_
    · intro i
      have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.2)
      subst hi
      rw [G.zeroForces_iff]
      refine ⟨Or.inl (Set.mem_singleton _), fun h ↦ ?_, hadj, fun w hadj_w _ ↦ ?_⟩
      · rcases h with hv | htake
        · exact hv₀₁ (Set.mem_singleton_iff.mp hv).symm
        · simp at htake
      · rcases hcases w with rfl | rfl
        · exact False.elim (G.loopless.irrefl v₀ hadj_w)
        · rfl
    · ext x
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, List.map_cons,
        List.map_nil, List.mem_singleton, Set.mem_univ, iff_true]
      exact hcases x
  have hconn0 : (G.induce ({v₀} : Set _)).Connected := by
    refine ⟨fun x y ↦ ?_⟩
    have hx : x = ⟨v₀, Set.mem_singleton v₀⟩ := Subtype.ext (Set.mem_singleton_iff.mp x.2)
    have hy : y = ⟨v₀, Set.mem_singleton v₀⟩ := Subtype.ext (Set.mem_singleton_iff.mp y.2)
    rw [hx, hy]
  have : Nonempty {s : Finset (Fin 2) // s.card = 1} := ⟨v₀⟩
  have hZ : G.zeroForcingNumber = 1 :=
    le_antisymm (by simpa using G.zeroForcingNumber_le_of_isZeroForcingSet hzf0)
      G.one_le_zeroForcingNumber
  have hZc : connectedZeroForcingNumber G = 1 := by
    refine le_antisymm
      (by
        simpa only [Set.ncard_singleton] using
          connectedZeroForcingNumber_le_of_isConnectedZeroForcingSet
            ((isConnectedZeroForcingSet_iff G ({v₀} : Set _)).mpr ⟨hzf0, hconn0⟩)) ?_
    rw [connectedZeroForcingNumber_def]
    refine le_csInf ⟨2, Set.univ,
        (isConnectedZeroForcingSet_iff G Set.univ).mpr ⟨G.isZeroForcingSet_univ, ?_⟩,
        by simp [Set.ncard_univ, hcard]⟩ ?_
    · refine {
        preconnected := by
          rintro ⟨x, hx⟩ ⟨y, hy⟩
          rcases hcases x with rfl | rfl <;> rcases hcases y with rfl | rfl
          · exact Reachable.refl _
          · exact Adj.reachable hadj
          · exact Adj.reachable hadj.symm
          · exact Reachable.refl _
        nonempty := ⟨⟨v₀, Set.mem_univ _⟩⟩
      }
    · rintro k ⟨B, hB, rfl⟩
      obtain ⟨x⟩ := ((isConnectedZeroForcingSet_iff G B).mp hB).2.nonempty
      have hBne : B.Nonempty := ⟨x.1, x.2⟩
      exact hBne.ncard_pos
  have huniv_tot : IsTotalZeroForcingSet G Set.univ :=
    (isTotalZeroForcingSet_iff G Set.univ).mpr ⟨G.isZeroForcingSet_univ, fun v _ ↦ by
      rcases hcases v with rfl | rfl
      · exact ⟨v₁, Set.mem_univ _, hadj⟩
      · exact ⟨v₀, Set.mem_univ _, hadj.symm⟩⟩
  have hZt : totalZeroForcingNumber G = 2 := by
    refine le_antisymm ?_ ?_
    · simpa [Set.ncard_univ, hcard] using
        totalZeroForcingNumber_le_of_isTotalZeroForcingSet huniv_tot
    · rw [totalZeroForcingNumber_def]
      refine le_csInf ⟨2, Set.univ, huniv_tot, by simp [Set.ncard_univ, hcard]⟩ ?_
      rintro k ⟨B, hB, rfl⟩
      have hB' := (isTotalZeroForcingSet_iff G B).mp hB
      have hBne : B.Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hz := hB'.1
        rw [hemp, G.isZeroForcingSet_empty_iff] at hz
        exact (not_isEmpty_of_nonempty _) hz
      obtain ⟨v, hv⟩ := hBne
      obtain ⟨w, hw, hadj_vw⟩ := hB'.2 v hv
      have hsub : ({v, w} : Set _) ⊆ B := by rintro x (rfl | rfl) <;> assumption
      calc 2 = ({v, w} : Set _).ncard := (Set.ncard_pair (G.ne_of_adj hadj_vw)).symm
        _ ≤ B.ncard := Set.ncard_le_ncard hsub (Set.toFinite B)
  exact ⟨hG, hZ, hZc, hZt, by decide⟩

/-- **Erratum witness for `th:genJohnson` at `(n, k, S) = (4, 2, {0})`**: $K(4, 2) \cong 3K_2$
is disconnected and has $Z_t(K(4, 2)) = 6 > 5 = \binom{4}{2} - \binom{0}{0}$. -/
theorem zeroForcing_genJohnsonGraph_errata_kneser :
    let G := genJohnsonGraph 4 2 {0}
    ¬ G.Connected ∧ totalZeroForcingNumber G = 6 ∧
      6 > (4).choose 2 - (4 - 2 * (2 - 0)).choose 0 := by
  let G := genJohnsonGraph 4 2 {0}
  have huniq : ∀ u v : {s : Finset (Fin 4) // s.card = 2},
      G.Adj u v ↔ v.1 = Finset.univ \ u.1 := by
    intro u v
    rw [genJohnsonGraph_adj, Finset.mem_singleton]
    refine ⟨fun ⟨_, hc⟩ ↦ ?_, fun heq ↦ ?_⟩
    · have hdisj : Disjoint u.1 v.1 := Finset.disjoint_iff_inter_eq_empty.mpr
        (Finset.card_eq_zero.mp hc)
      refine Finset.eq_of_subset_of_card_le (Finset.subset_sdiff.mpr ⟨Finset.subset_univ _,
        hdisj.symm⟩) ?_
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        u.2, v.2]
    · refine ⟨fun heq' ↦ ?_, ?_⟩
      · have hc0 : (u.1 ∩ v.1).card = 0 := by
          rw [heq, Finset.inter_sdiff_self, Finset.card_empty]
        rw [heq', Finset.inter_self, v.2] at hc0
        omega
      · rw [heq, Finset.inter_sdiff_self, Finset.card_empty]
  have hdisconn : ¬ G.Connected := by
    intro hconn
    let u₀ : {s : Finset (Fin 4) // s.card = 2} := ⟨{0, 1}, by decide⟩
    let v₀ : {s : Finset (Fin 4) // s.card = 2} := ⟨{0, 2}, by decide⟩
    obtain ⟨p⟩ := hconn u₀ v₀
    have hcomp : ∀ (x y : {s : Finset (Fin 4) // s.card = 2}),
        G.Walk x y → y = x ∨ y.1 = Finset.univ \ x.1 := by
      intro x y p'
      induction p' with
      | nil => exact Or.inl rfl
      | @cons a b c hadj _ ih =>
        have hba : b.1 = Finset.univ \ a.1 := (huniq a b).mp hadj
        rcases ih with rfl | hcb
        · exact Or.inr hba
        · left
          apply Subtype.ext
          rw [hcb, hba, Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)]
    rcases hcomp u₀ v₀ p with heq | heq
    · exact absurd (heq ▸ (by decide : (2 : Fin 4) ∈ v₀.1)) (by decide : (2 : Fin 4) ∉ u₀.1)
    · exact absurd (heq ▸ (by decide : (0 : Fin 4) ∈ v₀.1))
        (by decide : (0 : Fin 4) ∉ Finset.univ \ u₀.1)
  have hZt : totalZeroForcingNumber G = 6 := by
    have card_compl : ∀ v : {s : Finset (Fin 4) // s.card = 2},
        (Finset.univ \ v.1).card = 2 := fun v ↦ by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        v.2]
    have huniv : IsTotalZeroForcingSet G Set.univ :=
      (isTotalZeroForcingSet_iff G Set.univ).mpr ⟨G.isZeroForcingSet_univ, fun v _ ↦
        ⟨⟨Finset.univ \ v.1, card_compl v⟩, Set.mem_univ _, (huniq v _).mpr rfl⟩⟩
    have hcard : Fintype.card {s : Finset (Fin 4) // s.card = 2} = 6 := by decide
    refine le_antisymm (by simpa [Set.ncard_univ, hcard] using
      totalZeroForcingNumber_le_of_isTotalZeroForcingSet huniv) ?_
    rw [totalZeroForcingNumber_def]
    refine le_csInf ⟨6, Set.univ, huniv, by simp [Set.ncard_univ, hcard]⟩ ?_
    rintro d ⟨B, hB, rfl⟩
    have hB' := (isTotalZeroForcingSet_iff G B).mp hB
    have hBall : B = Set.univ := by
      refine Set.eq_univ_iff_forall.mpr fun v ↦ ?_
      let v' : {s : Finset (Fin 4) // s.card = 2} := ⟨Finset.univ \ v.1, card_compl v⟩
      have step_notMem : ∀ (m : ℕ) (x y : {s : Finset (Fin 4) // s.card = 2}),
          y.1 = Finset.univ \ x.1 → x ∉ (G.zeroForcingStep)^[m] B →
          y ∉ (G.zeroForcingStep)^[m] B → x ∉ (G.zeroForcingStep)^[m + 1] B := by
        intro m x y hyx hx_not hy_not hx_mem
        rw [Function.iterate_succ_apply', G.mem_zeroForcingStep] at hx_mem
        rcases hx_mem with hx | ⟨u, hu⟩
        · exact hx_not hx
        · rw [G.zeroForces_iff] at hu
          have hu_eq : u = y := Subtype.ext <| by
            have h1 := (huniq u x).mp hu.2.2.1
            have h2 := congrArg (fun s ↦ Finset.univ \ s) h1
            rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] at h2
            exact (hyx.trans h2).symm
          exact hy_not (hu_eq ▸ hu.1)
      have hpair : v ∈ B ∨ v' ∈ B := by
        by_contra hnone
        push Not at hnone
        have hstep_cl : ∀ m : ℕ, v ∉ (G.zeroForcingStep)^[m] B ∧
            v' ∉ (G.zeroForcingStep)^[m] B := fun m ↦ by
          induction m with
          | zero => exact hnone
          | succ m ih =>
            refine ⟨step_notMem m v v' rfl ih.1 ih.2, step_notMem m v' v ?_ ih.2 ih.1⟩
            exact (Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)).symm
        have hmem := hB'.1
        rw [G.isZeroForcingSet_iff, Set.eq_univ_iff_forall] at hmem
        obtain ⟨m, hm⟩ := (G.mem_zeroForcingClosure B v).mp (hmem v)
        exact (hstep_cl m).1 hm
      rcases hpair with hv | hv'
      · exact hv
      · obtain ⟨w, hw, hadj⟩ := hB'.2 v' hv'
        have hw_eq : w = v := Subtype.ext <| by
          rw [(huniq v' w).mp hadj]
          exact Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)
        exact hw_eq ▸ hw
    rw [hBall, Set.ncard_univ, Nat.card_eq_fintype_card, hcard]
  exact ⟨hdisconn, hZt, by decide⟩

/-- **Corollary 9**: For `1 ≤ k`, `2 * k ≤ n`, and `3 ≤ n` (excluding `(n, k) = (2, 1)` where
`Z_t(J(2, 1)) = 2 ≠ 1`),
`Z(J(n, k)) = Z_t(J(n, k)) = Z_c(J(n, k)) = n.choose k - (n - 2).choose (k - 1)`. -/
theorem zeroForcing_johnsonGraph {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) (h3 : 3 ≤ n) :
    let J := SimpleGraph.johnsonGraph (Fin n) k
    let bound := n.choose k - (n - 2).choose (k - 1)
    J.zeroForcingNumber = bound ∧
      totalZeroForcingNumber J = bound ∧
      connectedZeroForcingNumber J = bound := by
  intro J bound
  have hS_sub : ({k - 1} : Finset ℕ) ⊆ Finset.range k := by
    intro x hx
    rw [Finset.mem_singleton] at hx
    rw [Finset.mem_range]
    omega
  have hS_ne : ({k - 1} : Finset ℕ).Nonempty := ⟨k - 1, Finset.mem_singleton_self _⟩
  have hs_eq : ({k - 1} : Finset ℕ).min' hS_ne = k - 1 := Finset.min'_singleton _
  have hn' : 2 * k - ({k - 1} : Finset ℕ).min' hS_ne ≤ n := by rw [hs_eq]; omega
  have hcond : ({k - 1} : Finset ℕ) ≠ {0} ∨ 2 * k + 1 ≤ n := by
    by_cases hk1 : k = 1
    · right; omega
    · left
      intro heq
      have hmem : k - 1 ∈ ({0} : Finset ℕ) := heq ▸ Finset.mem_singleton_self (k - 1)
      rw [Finset.mem_singleton] at hmem
      omega
  have hIco : ({k - 1} : Finset ℕ) = Finset.Ico (({k - 1} : Finset ℕ).min' hS_ne) k := by
    rw [hs_eq]
    ext x
    simp only [Finset.mem_singleton, Finset.mem_Ico]
    omega
  have hth := (zeroForcing_genJohnsonGraph hS_sub hS_ne hn').2.2 hIco
  have hJ : J = genJohnsonGraph n k {k - 1} :=
    (genJohnsonGraph_singleton_pred_eq_johnsonGraph n hk).symm
  have hbound : n.choose k - (n - 2 * (k - ({k - 1} : Finset ℕ).min' hS_ne)).choose
      (({k - 1} : Finset ℕ).min' hS_ne) = bound := by
    rw [hs_eq]
    have h2 : 2 * (k - (k - 1)) = 2 := by omega
    rw [h2]
  rw [hbound] at hth
  rw [hJ]
  exact ⟨hth.1, (hth.2 hcond).1, (hth.2 hcond).2⟩

end GenJohnsonTheorem

end Papers.arxiv_2302_07757
