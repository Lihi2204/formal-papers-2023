module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Leone, Salvatore F. E. Oliviero,
   Alioscia Hamma, "Learning t-doped stabilizer states", arXiv:2305.15398,
   https://arxiv.org/abs/2305.15398, DOI: https://doi.org/10.22331/q-2024-05-27-1361. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15398.CliffordStabilizer
public import Papers.arxiv_2305_15398.CliffordGates
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Constructive Clifford Diagonalizer and Stabilizer State Equivalence

This module proves:
- The constructive Clifford diagonalizer theorem (Section 2, Eqs. (261)–(265); Section 5, L343;
  Appendix B, L409): for any unit $n$-qubit state $|\psi\rangle$ with stabilizer dimension
  $m = \dim_{\mathbb{F}_2} G_\psi$, there exists a Clifford circuit $\mathcal{D} \in \mathcal{C}_n$
  of at most $m(3n + 2) = O(n^2)$ elementary Clifford gates such that
  $\mathcal{D} \Pi_\psi \mathcal{D}^\dagger = |0\rangle\langle 0|^{\otimes m} \otimes I_{[n-m]}$
  and $|\psi\rangle = \mathcal{D}^\dagger(|0\rangle^{\otimes m} \otimes |\phi\rangle)$,
- The equivalence of stabilizer state definitions (Appendix A.1, L380–392):
  $|\sigma\rangle = C|0\rangle^{\otimes n}$ for $C \in \mathcal{C}_n$ iff $|G_\sigma| = 2^n$,
  together with Eq. (386), Eq. (390), and $\mathrm{tr}(P\sigma) \in \{-1, 0, 1\}$.
-/

public section

namespace Papers.arxiv_2305_15398

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped ComplexOrder

/-- Inductive partial diagonalizer: given `k ≤ finrank (stabilizerGroup ψ hψ)`, constructs a
Clifford circuit `L` of length `≤ k * (3 * n + 2)` such that `Z_0, ..., Z_{k-1}` all stabilize
`evalCliffordCircuit L |ψ⟩` with eigenvalue `+1`. -/
theorem exists_partial_diagonalizer {n : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1) :
    ∀ k : ℕ, k ≤ Module.finrank (ZMod 2) (stabilizerGroup ψ hψ) →
      ∃ L : List (CliffordGate n), L.length ≤ k * (3 * n + 2) ∧
        ∀ i : Fin n, i.1 < k →
          pauliExpect (unitaryEquiv (evalCliffordCircuit L).1 ψ) (zGen i) = 1 := by
  intro k
  induction k with
  | zero =>
      intro _
      exact ⟨[], by simp, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
      intro hk
      have hkn : k < n := lt_of_lt_of_le (Nat.lt_succ_self k)
        (le_trans hk (finrank_stabilizerGroup_le ψ hψ))
      obtain ⟨L₀, hL₀len, hL₀z⟩ := ih (Nat.le_of_succ_le hk)
      let D₀ := evalCliffordCircuit L₀
      let ψ₀ := unitaryEquiv D₀.1 ψ
      have hψ₀ : ‖ψ₀‖ = 1 := by rw [(unitaryEquiv D₀.1).norm_map, hψ]
      have hfin₀ : Module.finrank (ZMod 2) (stabilizerGroup ψ₀ hψ₀) =
          Module.finrank (ZMod 2) (stabilizerGroup ψ hψ) := finrank_stabilizerGroup_clifford D₀ hψ
      -- Step 1: Pick `g ∈ stabilizerGroup ψ₀ \ zPrefixSubmodule k n` and clear bits `< k`.
      have hsub : zPrefixSubmodule k n ≤ stabilizerGroup ψ₀ hψ₀ := by
        intro p hp
        have hp' := mem_zPrefixSubmodule_iff.mp hp
        have hpz : p = ∑ i : Fin n, if i.1 < k then p.2 i • zGen i else 0 := by
          apply Prod.ext
          · rw [hp'.1, Prod.fst_sum]
            symm
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            split_ifs <;> simp [zGen_fst]
          · ext r
            rw [Prod.snd_sum, Finset.sum_apply]
            by_cases hr : r.1 < k
            · rw [Finset.sum_eq_single r]
              · simp [hr, zGen_snd]
              · intro j _ hj
                by_cases hjk : j.1 < k <;> simp [hjk, zGen_snd, Pi.single_eq_of_ne hj.symm]
              · intro h; exact absurd (Finset.mem_univ r) h
            · rw [hp'.2 r (Nat.le_of_not_lt hr)]
              symm
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              by_cases hjk : j.1 < k
              · have hjr : j ≠ r := fun h ↦ hr (h ▸ hjk)
                simp [hjk, zGen_snd, Pi.single_eq_of_ne hjr.symm]
              · simp [hjk]
        rw [hpz]
        refine (stabilizerGroup ψ₀ hψ₀).sum_mem fun i _ ↦ ?_
        by_cases hi : i.1 < k
        · simp only [hi, ↓reduceIte]
          exact (stabilizerGroup ψ₀ hψ₀).smul_mem _
            (by rw [mem_stabilizerGroup_iff, hL₀z i hi, abs_one])
        · simp [hi]
      have hstrict : zPrefixSubmodule k n < stabilizerGroup ψ₀ hψ₀ := by
        refine lt_of_le_of_ne hsub fun heq ↦ ?_
        have hfr := congrArg
          (fun S : Submodule (ZMod 2) (PauliLabel n) ↦ Module.finrank (ZMod 2) S) heq
        rw [finrank_zPrefixSubmodule (Nat.le_of_lt hkn), hfin₀] at hfr
        omega
      obtain ⟨g₀, hg₀mem, hg₀not⟩ := IsConcreteLE.exists_of_lt hstrict
      let g₁ : PauliLabel n := g₀ + ∑ i : Fin n, if i.1 < k then g₀.2 i • zGen i else 0
      have hg₁_mem : g₁ ∈ stabilizerGroup ψ₀ hψ₀ := by
        refine (stabilizerGroup ψ₀ hψ₀).add_mem hg₀mem ?_
        refine (stabilizerGroup ψ₀ hψ₀).sum_mem fun i _ ↦ ?_
        by_cases hi : i.1 < k
        · simp only [hi, ↓reduceIte]
          exact (stabilizerGroup ψ₀ hψ₀).smul_mem _
            (by rw [mem_stabilizerGroup_iff, hL₀z i hi, abs_one])
        · simp [hi]
      have hg₁_x_lt : ∀ i : Fin n, i.1 < k → g₁.1 i = 0 := by
        intro i hi
        have hcomm := stabilizerGroup_isotropic ψ₀ hψ₀ hg₀mem
        have hsymp : sympForm g₀ (zGen i) = 0 := (mem_sympOrtho_iff.mp hcomm) (zGen i)
          (by rw [mem_stabilizerGroup_iff, hL₀z i hi, abs_one])
        have hx0 : g₀.1 i = 0 := by rwa [sympForm_zGen] at hsymp
        have hsum0 : (∑ j : Fin n, if j.1 < k then g₀.2 j • zGen j else 0).1 = 0 := by
          rw [Prod.fst_sum]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          split_ifs <;> simp [zGen_fst]
        change g₀.1 i + (∑ j : Fin n, if j.1 < k then g₀.2 j • zGen j else 0).1 i = 0
        rw [hsum0, hx0]; rfl
      have hg₁_z_lt : ∀ i : Fin n, i.1 < k → g₁.2 i = 0 := by
        intro i hi
        have hsum_i : (∑ j : Fin n, if j.1 < k then g₀.2 j • (zGen j).2 else 0) i = g₀.2 i := by
          rw [Finset.sum_apply, Finset.sum_eq_single i]
          · simp [hi, zGen_snd]
          · intro j _ hji
            by_cases hj : j.1 < k
            · simp [hj, zGen_snd, Pi.single_eq_of_ne (Ne.symm hji)]
            · simp [hj]
          · intro h; exact absurd (Finset.mem_univ i) h
        have h2 : ∀ a : ZMod 2, a + a = 0 := fun a ↦ by
          rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide
        change g₀.2 i + (∑ j : Fin n, if j.1 < k then g₀.2 j • zGen j else 0).2 i = 0
        have h2nd : (∑ j : Fin n, if j.1 < k then g₀.2 j • zGen j else 0).2 i = g₀.2 i := by
          rw [← hsum_i, Prod.snd_sum, Finset.sum_apply, Finset.sum_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> rfl
        rw [h2nd, h2]
      have hg₁_ne : g₁ ≠ 0 := by
        intro h0
        apply hg₀not
        have hge : g₀ = ∑ i : Fin n, if i.1 < k then g₀.2 i • zGen i else 0 := by
          have := congrArg (g₀ + ·) h0
          rw [← add_assoc, pauliLabel_add_self, zero_add, add_zero] at this
          exact this.symm
        rw [hge]
        refine (zPrefixSubmodule k n).sum_mem fun i _ ↦ ?_
        by_cases hi : i.1 < k
        · simp only [hi, ↓reduceIte]
          exact (zPrefixSubmodule k n).smul_mem _ (zGen_mem_zPrefixSubmodule hi)
        · simp [hi]
      -- Find a qubit `j₀ ≥ k` where `g₁` is nontrivial.
      obtain ⟨j₀, hj₀_ge, hj₀_nt⟩ : ∃ j₀ : Fin n, k ≤ j₀.1 ∧ (g₁.1 j₀ = 1 ∨ g₁.2 j₀ = 1) := by
        by_contra hall
        push Not at hall
        apply hg₁_ne
        apply Prod.ext <;> ext j
        · by_cases hj : j.1 < k
          · exact hg₁_x_lt j hj
          · rcases zmod2_eq_zero_or_one (g₁.1 j) with h | h
            · exact h
            · exact absurd h (hall j (Nat.le_of_not_lt hj)).1
        · by_cases hj : j.1 < k
          · exact hg₁_z_lt j hj
          · rcases zmod2_eq_zero_or_one (g₁.2 j) with h | h
            · exact h
            · exact absurd h (hall j (Nat.le_of_not_lt hj)).2
      -- Step 2: Swap `j₀` with `q_k = ⟨k, hkn⟩`.
      let qk : Fin n := ⟨k, hkn⟩
      let L_swap : List (CliffordGate n) := [.swap j₀ qk]
      let ψ₁ := unitaryEquiv (evalCliffordCircuit L_swap).1 ψ₀
      have hψ₁ : ‖ψ₁‖ = 1 := by rw [(unitaryEquiv _).norm_map, hψ₀]
      let σ : Equiv.Perm (Fin n) := Equiv.swap j₀ qk
      let g₂ : PauliLabel n := (g₁.1 ∘ σ, g₁.2 ∘ σ)
      have hg₂_mem : g₂ ∈ stabilizerGroup ψ₁ hψ₁ := by
        have hconj := permQubits_conj_pauliMat σ g₂
        have hinv : (g₂.1 ∘ σ, g₂.2 ∘ σ) = g₁ := by
          apply Prod.ext <;> ext i <;> simp [g₂, σ]
        rw [hinv] at hconj
        have hU : evalCliffordCircuit L_swap = permQubits σ := by
          simp [L_swap, evalCliffordCircuit_cons, evalCliffordCircuit_nil, toClifford_swap, σ]
        rw [mem_stabilizerGroup_iff]
        have he := pauliExpect_conj_fwd (permQubits σ) ψ₀ (s := 1)
          (by simpa [permQubits_val] using hconj)
        simpa [ψ₁, hU, he] using mem_stabilizerGroup_iff hψ₀ |>.mp hg₁_mem
      have hψ₁_z : ∀ i : Fin n, i.1 < k → pauliExpect ψ₁ (zGen i) = 1 := by
        intro i hi
        have hU : evalCliffordCircuit L_swap = permQubits σ := by
          simp [L_swap, evalCliffordCircuit_cons, evalCliffordCircuit_nil, toClifford_swap, σ]
        have hfix_i : σ i = i :=
          Equiv.swap_apply_of_ne_of_ne (by intro h; subst h; omega)
            (by intro h; have := congrArg Fin.val h; simp [qk] at this; omega)
        have hfix_z : ((zGen i).1 ∘ σ, (zGen i).2 ∘ σ) = zGen i := by
          apply Prod.ext
          · ext r; simp [zGen_fst]
          · ext r
            simp only [Function.comp_apply, zGen_snd]
            by_cases hr : r = i
            · subst hr; rw [hfix_i]
            · have hr' : σ r ≠ i := fun h ↦ hr (σ.injective (h.trans hfix_i.symm))
              simp [Pi.single_eq_of_ne hr, Pi.single_eq_of_ne hr']
        have hconj := permQubits_conj_pauliMat σ (zGen i)
        rw [hfix_z] at hconj
        have he := pauliExpect_zGen_preserved (U := permQubits σ) (ψ := ψ₀)
          (by simpa [permQubits_val] using hconj)
        rw [← hL₀z i hi]
        simpa [ψ₁, hU] using he
      have hg₂_lt : ∀ i : Fin n, i.1 < k → g₂.1 i = 0 ∧ g₂.2 i = 0 := by
        intro i hi
        have hfix_i : σ i = i :=
          Equiv.swap_apply_of_ne_of_ne (by intro h; subst h; omega)
            (by intro h; have := congrArg Fin.val h; simp [qk] at this; omega)
        exact ⟨by simp [g₂, hfix_i, hg₁_x_lt i hi], by simp [g₂, hfix_i, hg₁_z_lt i hi]⟩
      have hg₂_qk : g₂.1 qk = 1 ∨ g₂.2 qk = 1 := by
        simpa [g₂, σ] using hj₀_nt
      -- Step 3: Turn all coordinates `j ∈ l` into `I` or `Z`, leaving coordinates outside `l`
      -- fixed.
      have hstep3 : ∀ (l : List (Fin n)), (∀ j ∈ l, k ≤ j.1) →
          ∀ (φ : Qubits n) (hφ : ‖φ‖ = 1) (g : PauliLabel n),
            g ∈ stabilizerGroup φ hφ →
            (∀ i : Fin n, i.1 < k → pauliExpect φ (zGen i) = 1) →
            (g.1 qk = 1 ∨ g.2 qk = 1) →
            ∃ (L : List (CliffordGate n)) (g' : PauliLabel n),
              L.length ≤ 2 * l.length ∧
              g' ∈ stabilizerGroup (unitaryEquiv (evalCliffordCircuit L).1 φ)
                (by rw [(unitaryEquiv _).norm_map, hφ]) ∧
              (∀ i : Fin n, i.1 < k →
                pauliExpect (unitaryEquiv (evalCliffordCircuit L).1 φ) (zGen i) = 1) ∧
              (∀ i, i ∉ l → g'.1 i = g.1 i ∧ g'.2 i = g.2 i) ∧
              (∀ j ∈ l, g'.1 j = 0) ∧
              (g'.1 qk = 1 ∨ g'.2 qk = 1) := by
        intro l
        induction l with
        | nil =>
            intro _ φ hφ g hg hφz hgqk
            exact ⟨[], g, by simp, by simpa [evalCliffordCircuit_nil] using hg,
              by simpa [evalCliffordCircuit_nil] using hφz, fun _ _ ↦ ⟨rfl, rfl⟩, by simp, hgqk⟩
        | cons j rest ih_l =>
            intro hge φ hφ g hg hφz hgqk
            obtain ⟨Lr, gr, hLrlen, hgrmem, hgrz, hgrout, hgrrest, hgrqk⟩ :=
              ih_l (fun r hr ↦ hge r (List.mem_cons_of_mem j hr)) φ hφ g hg hφz hgqk
            let φr := unitaryEquiv (evalCliffordCircuit Lr).1 φ
            have hφr : ‖φr‖ = 1 := by rw [(unitaryEquiv _).norm_map, hφ]
            obtain ⟨Lj, gj, hLjlen, hgjx, hgjz, hgjother, hgjmem, hgjpres⟩ :=
              reduce_coord_to_Z j φr hφr gr hgrmem
            have hjk : k ≤ j.1 := hge j List.mem_cons_self
            refine ⟨Lr ++ Lj, gj, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simp only [List.length_append, List.length_cons]; omega
            · simpa only [evalCliffordCircuit_append, Subgroup.coe_mul, unitaryEquiv_mul] using
                hgjmem
            · intro i hi
              simp only [evalCliffordCircuit_append, Subgroup.coe_mul, unitaryEquiv_mul]
              rw [hgjpres i (by intro h; subst h; omega), hgrz i hi]
            · intro i hi
              have hij : i ≠ j := fun h ↦ hi (h ▸ List.mem_cons_self)
              have hir : i ∉ rest := fun h ↦ hi (List.mem_cons_of_mem j h)
              rw [(hgjother i hij).1, (hgjother i hij).2]
              exact hgrout i hir
            · intro r hr
              rcases List.mem_cons.mp hr with rfl | hrr
              · exact hgjx
              · by_cases hrj : r = j
                · subst hrj; exact hgjx
                · rw [(hgjother r hrj).1]; exact hgrrest r hrr
            · by_cases hqj : qk = j
              · subst hqj; right; exact hgjz.mpr hgrqk
              · rw [(hgjother qk hqj).1, (hgjother qk hqj).2]; exact hgrqk
      let tailList : List (Fin n) := (List.finRange n).filter fun j ↦ decide (k ≤ j.1)
      have htail_ge : ∀ j ∈ tailList, k ≤ j.1 := fun j hj ↦ by
        simp only [tailList, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hj
        exact hj
      have htail_len : tailList.length ≤ n := by
        simpa [List.length_finRange] using List.length_filter_le (fun j : Fin n ↦ decide (k ≤ j.1))
          (List.finRange n)
      obtain ⟨L_z, g₃, hLzlen, hg₃mem, hψ₂z, hg₃out, hg₃x_tail, hg₃qk⟩ :=
        hstep3 tailList htail_ge ψ₁ hψ₁ g₂ hg₂_mem hψ₁_z hg₂_qk
      let ψ₂ := unitaryEquiv (evalCliffordCircuit L_z).1 ψ₁
      have hψ₂ : ‖ψ₂‖ = 1 := by rw [(unitaryEquiv _).norm_map, hψ₁]
      have hg₃_x0 : g₃.1 = 0 := by
        ext j
        by_cases hj : k ≤ j.1
        · exact hg₃x_tail j (by simp [tailList, hj])
        · have hjlt : j.1 < k := Nat.lt_of_not_le hj
          have hnot : j ∉ tailList := by simp [tailList, hj]
          rw [(hg₃out j hnot).1, (hg₂_lt j hjlt).1]
          rfl
      have hg₃_z_lt : ∀ i : Fin n, i.1 < k → g₃.2 i = 0 := fun i hi ↦ by
        have hnot : i ∉ tailList := by simp [tailList]; omega
        rw [(hg₃out i hnot).2, (hg₂_lt i hi).2]
      have hg₃_z_qk : g₃.2 qk = 1 := by
        rcases hg₃qk with hx | hz
        · exfalso; have h0 : g₃.1 qk = 0 :=
          congrFun hg₃_x0 qk; rw [h0] at hx; exact absurd hx (by decide)
        · exact hz
      -- Step 4: Eliminate every `Z` bit of `g₃` at positions `j > k` using `CNOT_{j → qk}`.
      have hstep4 : ∀ (l : List (Fin n)), (∀ j ∈ l, k < j.1) →
          ∀ (φ : Qubits n) (hφ : ‖φ‖ = 1) (g : PauliLabel n),
            g ∈ stabilizerGroup φ hφ →
            (∀ i : Fin n, i.1 < k → pauliExpect φ (zGen i) = 1) →
            g.1 = 0 →
            g.2 qk = 1 →
            ∃ (L : List (CliffordGate n)) (g' : PauliLabel n),
              L.length ≤ l.length ∧
              g' ∈ stabilizerGroup (unitaryEquiv (evalCliffordCircuit L).1 φ)
                (by rw [(unitaryEquiv _).norm_map, hφ]) ∧
              (∀ i : Fin n, i.1 < k →
                pauliExpect (unitaryEquiv (evalCliffordCircuit L).1 φ) (zGen i) = 1) ∧
              g'.1 = 0 ∧
              g'.2 qk = 1 ∧
              (∀ i, i ∉ l → g'.2 i = g.2 i) ∧
              (∀ j ∈ l, g'.2 j = 0) := by
        intro l
        induction l with
        | nil =>
            intro _ φ hφ g hg hφz hgx hgzqk
            exact ⟨[], g, by simp, by simpa [evalCliffordCircuit_nil] using hg,
              by simpa [evalCliffordCircuit_nil] using hφz, hgx, hgzqk, fun _ _ ↦ rfl, by simp⟩
        | cons j rest ih_l =>
            intro hgt φ hφ g hg hφz hgx hgzqk
            obtain ⟨Lr, gr, hLrlen, hgrmem, hgrz, hgrx, hgrqk, hgrout, hgrrest⟩ :=
              ih_l (fun r hr ↦ hgt r (List.mem_cons_of_mem j hr)) φ hφ g hg hφz hgx hgzqk
            let φr := unitaryEquiv (evalCliffordCircuit Lr).1 φ
            have hφr : ‖φr‖ = 1 := by rw [(unitaryEquiv _).norm_map, hφ]
            have hjk : k < j.1 := hgt j List.mem_cons_self
            have hjne : j ≠ qk := fun h ↦ by have := congrArg Fin.val h; simp [qk] at this; omega
            rcases zmod2_eq_zero_or_one (gr.2 j) with hgrj | hgrj
            · refine ⟨Lr, gr, by simp only [List.length_cons]; omega, hgrmem, hgrz, hgrx, hgrqk,
                ?_, ?_⟩
              · intro i hi
                exact hgrout i (fun h ↦ hi (List.mem_cons_of_mem j h))
              · intro r hr
                rcases List.mem_cons.mp hr with rfl | hrr
                · exact hgrj
                · exact hgrrest r hrr
            · -- Apply `CNOT_{j → qk}`: maps `Z_j Z_qk ↦ Z_qk`!
              let gj : PauliLabel n := (0, Function.update gr.2 j 0)
              have hinv : (Function.update gj.1 qk (gj.1 qk + gj.1 j),
                  Function.update gj.2 j (gj.2 j + gj.2 qk)) = gr := by
                apply Prod.ext
                · rw [hgrx]; ext r; by_cases hr : r = qk <;> simp [gj, hr]
                · ext r
                  by_cases hr : r = j
                  · subst hr; simp [gj, Function.update_of_ne hjne.symm, hgrqk, hgrj]
                  · simp [gj, hr]
              obtain ⟨sc, hsc, hconj⟩ := cnot_conj_pauliMat j qk hjne gj
              rw [hinv] at hconj
              refine ⟨Lr ++ [.cnot j qk hjne], gj,
                by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
                ?_, ?_, rfl, ?_, ?_, ?_⟩
              · simp only [evalCliffordCircuit_append, Subgroup.coe_mul, unitaryEquiv_mul,
                  evalCliffordCircuit_cons, evalCliffordCircuit_nil, one_mul, toClifford_cnot,
                  mem_stabilizerGroup_iff]
                rw [pauliExpect_conj_fwd (placedCNOT j qk hjne) φr
                  (by simpa [placedCNOT_val] using hconj), abs_mul]
                have hsc1 : |sc| = 1 := by rcases hsc with rfl | rfl <;> simp
                rw [hsc1, one_mul]
                exact mem_stabilizerGroup_iff hφr |>.mp hgrmem
              · intro i hi
                simp only [evalCliffordCircuit_append, Subgroup.coe_mul, unitaryEquiv_mul,
                  evalCliffordCircuit_cons, evalCliffordCircuit_nil, one_mul, toClifford_cnot]
                have hij : i ≠ j := fun h ↦ by subst h; omega
                have hiq : i ≠ qk := fun h ↦ by
                  have := congrArg Fin.val h; simp [qk] at this; omega
                rw [pauliExpect_zGen_preserved (U := placedCNOT j qk hjne)
                  (by simpa [placedCNOT_val] using cnot_conj_zGen_of_ne hjne hij hiq), hgrz i hi]
              · simp [gj, Function.update_of_ne hjne.symm, hgrqk]
              · intro i hi
                have hij : i ≠ j := fun h ↦ hi (h ▸ List.mem_cons_self)
                have hir : i ∉ rest := fun h ↦ hi (List.mem_cons_of_mem j h)
                simp [gj, hij, hgrout i hir]
              · intro r hr
                rcases List.mem_cons.mp hr with rfl | hrr
                · simp [gj]
                · by_cases hrj : r = j
                  · subst hrj; simp [gj]
                  · simp [gj, hrj, hgrrest r hrr]
      let strictTail : List (Fin n) := (List.finRange n).filter fun j ↦ decide (k < j.1)
      have hst_gt : ∀ j ∈ strictTail, k < j.1 := fun j hj ↦ by
        simp only [strictTail, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq] at hj
        exact hj
      have hst_len : strictTail.length ≤ n := by
        simpa [List.length_finRange] using List.length_filter_le (fun j : Fin n ↦ decide (k < j.1))
          (List.finRange n)
      obtain ⟨L_cnot, g₄, hLcnotlen, hg₄mem, hψ₃z, hg₄x, hg₄qk, hg₄out, hg₄st⟩ :=
        hstep4 strictTail hst_gt ψ₂ hψ₂ g₃ hg₃mem hψ₂z hg₃_x0 hg₃_z_qk
      let ψ₃ := unitaryEquiv (evalCliffordCircuit L_cnot).1 ψ₂
      have hψ₃ : ‖ψ₃‖ = 1 := by rw [(unitaryEquiv _).norm_map, hψ₂]
      have hg₄_eq : g₄ = zGen qk := by
        apply Prod.ext
        · rw [hg₄x, zGen_fst]
        · ext i
          rw [zGen_snd]
          by_cases hi : i = qk
          · subst hi; simp [hg₄qk]
          · simp only [Pi.single_eq_of_ne hi]
            by_cases hlt : i.1 < k
            · have hnot : i ∉ strictTail := by simp [strictTail]; omega
              rw [hg₄out i hnot, hg₃_z_lt i hlt]
            · have hgt : k < i.1 := by
                have hne : i.1 ≠ k := fun h ↦ hi (Fin.ext h)
                omega
              exact hg₄st i (by simp [strictTail, hgt])
      rw [hg₄_eq, mem_stabilizerGroup_iff] at hg₄mem
      -- Step 5: Fix the sign of `Z_qk` using `X_qk` if `pauliExpect ψ₃ (zGen qk) = -1`.
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hg₄mem with hpos | hneg
      · refine ⟨L₀ ++ L_swap ++ L_z ++ L_cnot, ?_, ?_⟩
        · simp only [List.length_append, L_swap, List.length_cons, List.length_nil]
          have : (k + 1) * (3 * n + 2) = k * (3 * n + 2) + (3 * n + 2) := by ring
          omega
        · intro i hi
          have hstate : unitaryEquiv (evalCliffordCircuit (L₀ ++ L_swap ++ L_z ++ L_cnot)).1 ψ =
              ψ₃ := by
            simp only [evalCliffordCircuit_append, Subgroup.coe_mul, unitaryEquiv_mul,
              ψ₃, ψ₂, ψ₁, ψ₀, D₀]
          rw [hstate]
          by_cases hik : i.1 < k
          · exact hψ₃z i hik
          · have hiq : i = qk := Fin.ext (by dsimp [qk]; omega)
            rw [hiq]; exact hpos
      · refine ⟨L₀ ++ L_swap ++ L_z ++ L_cnot ++ [.pauliX qk], ?_, ?_⟩
        · simp only [List.length_append, L_swap, List.length_cons, List.length_nil]
          have : (k + 1) * (3 * n + 2) = k * (3 * n + 2) + (3 * n + 2) := by ring
          omega
        · intro i hi
          have hstate : unitaryEquiv
              (evalCliffordCircuit (L₀ ++ L_swap ++ L_z ++ L_cnot ++ [.pauliX qk])).1 ψ =
              unitaryEquiv (CliffordGate.pauliX qk).toClifford.1 ψ₃ := by
            simp only [evalCliffordCircuit_append, Subgroup.coe_mul, unitaryEquiv_mul,
              evalCliffordCircuit_cons, evalCliffordCircuit_nil, one_mul, ψ₃, ψ₂, ψ₁, ψ₀, D₀]
          rw [hstate]
          by_cases hik : i.1 < k
          · have hiq : i ≠ qk := fun h ↦ by have := congrArg Fin.val h; simp [qk] at this; omega
            have hconj : ((CliffordGate.pauliX qk).toClifford.1 : Matrix _ _ ℂ)ᴴ *
                pauliMat (zGen i) * ((CliffordGate.pauliX qk).toClifford.1 : Matrix _ _ ℂ) =
                pauliMat (zGen i) := by
              rw [toClifford_pauliX_val, conjTranspose_pauliMat,
                pauliMat_mul_comm (xGen qk) (zGen i), sympForm_xGen_zGen]
              simp only [hiq.symm, ↓reduceIte, ZMod.val_zero, pow_zero, one_smul,
                Matrix.mul_assoc, pauliMat_mul_self, mul_one]
            rw [pauliExpect_zGen_preserved hconj, hψ₃z i hik]
          · have hiq : i = qk := Fin.ext (by dsimp [qk]; omega)
            rw [hiq]
            have hconj : ((CliffordGate.pauliX qk).toClifford.1 : Matrix _ _ ℂ)ᴴ *
                pauliMat (zGen qk) * ((CliffordGate.pauliX qk).toClifford.1 : Matrix _ _ ℂ) =
                ((-1 : ℝ) : ℂ) • pauliMat (zGen qk) := by
              rw [toClifford_pauliX_val, conjTranspose_pauliMat,
                pauliMat_mul_comm (xGen qk) (zGen qk), sympForm_xGen_zGen]
              simp only [↓reduceIte, ZMod.val_one, pow_one, Matrix.smul_mul, Matrix.mul_assoc,
                pauliMat_mul_self, mul_one]
              norm_num
            rw [pauliExpect_conj_fwd (CliffordGate.pauliX qk).toClifford ψ₃ hconj, hneg]
            norm_num

/-! ### Full Diagonalizer Theorem (Section 2, Eqs. (261)–(265)) -/

/-- The finset of elements of `zPrefixSubmodule m n`. -/
noncomputable def zPrefixFinset (m n : ℕ) : Finset (PauliLabel n) := by
  classical
  exact Finset.univ.filter fun p ↦ p ∈ zPrefixSubmodule m n

/-- Sum over `zPrefixSubmodule m n` equals
$2^m (|0\rangle\langle 0|^{\otimes m} \otimes I_{n-m})$. -/
theorem zeroPrefixProj_eq_avg_zPrefix {m n : ℕ} (hm : m ≤ n) :
    zeroPrefixProj m n =
      ((2 ^ m : ℂ)⁻¹) • ∑ g ∈ zPrefixFinset m n, pauliMat g := by
  classical
  ext x y
  simp only [zeroPrefixProj_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    have hterm : ∀ g ∈ zPrefixFinset m n,
        pauliMat g x x = (signVal (vecToBool g.2 ⬝ᵥ x) : ℂ) := by
      intro g hg
      have hg' := mem_zPrefixSubmodule_iff.mp (by simpa [zPrefixFinset] using hg)
      have hy0 : yCount g = 0 := by
        rw [show g = (0, g.2) from Prod.ext hg'.1 rfl]; exact yCount_zero_fst _
      rw [pauliMat_apply, hg'.1, vecToBool_zero, add_zero, hy0, pow_zero, one_mul]
      simp
    rw [Finset.sum_congr rfl hterm]
    by_cases h0 : ∀ i : Fin n, i.1 < m → x i = false
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h0 hn)]
      have hall1 : ∀ g ∈ zPrefixFinset m n, (signVal (vecToBool g.2 ⬝ᵥ x) : ℂ) = 1 := by
        intro g hg
        have hg' := mem_zPrefixSubmodule_iff.mp (by simpa [zPrefixFinset] using hg)
        have hdot0 : vecToBool g.2 ⬝ᵥ x = false := by
          rw [dotProduct]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          by_cases hi : i.1 < m
          · simp [h0 i hi, Bool.mul_eq_and]; rfl
          · simp [vecToBool_apply, hg'.2 i (Nat.le_of_not_lt hi), zmodToBool_zero,
              Bool.mul_eq_and]; rfl
        rw [hdot0, signVal_false, Complex.ofReal_one]
      rw [Finset.sum_congr rfl hall1, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : (zPrefixFinset m n).card = 2 ^ m := by
        have : (zPrefixFinset m n).card = Nat.card (zPrefixSubmodule m n) := by
          rw [Nat.card_eq_fintype_card, zPrefixFinset]
          exact (Fintype.card_subtype _).symm
        rw [this, natCard_submodule_pauliLabel, finrank_zPrefixSubmodule hm]
      rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
      exact (inv_mul_cancel₀ (pow_ne_zero m (by norm_num))).symm
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h0)]
      push Not at h0
      obtain ⟨i₀, hi₀m, hi₀ne⟩ := h0
      have hxi₀ : x i₀ = true := by cases hb : x i₀ <;> simp_all
      have hsum0 : ∑ g ∈ zPrefixFinset m n, (signVal (vecToBool g.2 ⬝ᵥ x) : ℂ) = 0 := by
        have hneg : ∑ g ∈ zPrefixFinset m n, (signVal (vecToBool g.2 ⬝ᵥ x) : ℂ) =
            ∑ g ∈ zPrefixFinset m n, -(signVal (vecToBool g.2 ⬝ᵥ x) : ℂ) := by
          refine Finset.sum_nbij (zGen i₀ + ·) ?_ ?_ ?_ ?_
          · intro g hg
            simp only [zPrefixFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
            exact (zPrefixSubmodule m n).add_mem (zGen_mem_zPrefixSubmodule hi₀m) hg
          · intro g₁ _ g₂ _ h; exact add_left_cancel h
          · intro g hg
            refine ⟨zGen i₀ + g, ?_, ?_⟩
            · simp only [Finset.mem_coe, zPrefixFinset, Finset.mem_filter, Finset.mem_univ,
                true_and] at hg ⊢
              exact (zPrefixSubmodule m n).add_mem (zGen_mem_zPrefixSubmodule hi₀m) hg
            · dsimp only; rw [← add_assoc, pauliLabel_add_self, zero_add]
          · intro g _
            have hdot : vecToBool (zGen i₀ + g).2 ⬝ᵥ x = !(vecToBool g.2 ⬝ᵥ x) := by
              rw [Prod.snd_add, zGen_snd, vecToBool_add, add_dotProduct,
                vecToBool_single_dotProduct, hxi₀]
              cases vecToBool g.2 ⬝ᵥ x <;> rfl
            rw [hdot, signVal_not, Complex.ofReal_neg, neg_neg]
        rw [Finset.sum_neg_distrib] at hneg
        have : (2 : ℂ) * ∑ g ∈ zPrefixFinset m n, (signVal (vecToBool g.2 ⬝ᵥ x) : ℂ) = 0 := by
          linear_combination hneg
        exact (mul_eq_zero.mp this).resolve_left (by norm_num)
      rw [hsum0, mul_zero]
  · simp only [hxy, ↓reduceIte]
    have h0 : ∑ g ∈ zPrefixFinset m n, pauliMat g x y = 0 := by
      refine Finset.sum_eq_zero fun g hg ↦ ?_
      have hg' := mem_zPrefixSubmodule_iff.mp (by simpa [zPrefixFinset] using hg)
      rw [pauliMat_apply, hg'.1, vecToBool_zero, add_zero]
      simp [Ne.symm hxy]
    rw [h0, mul_zero]

/-- **Constructive Diagonalizer Theorem** (Section 2, Eqs. (261)–(265); Section 5, L343;
Appendix B, L409):
For any unit $n$-qubit state $|\psi\rangle$ with stabilizer dimension $m = \dim_{\mathbb{F}_2}
G_\psi$,
there exists a Clifford circuit `L` of at most $m(3n + 2) = O(n^2)$ elementary gates with unitary
$\mathcal{D} = \mathrm{evalCliffordCircuit}(L) \in \mathcal{C}_n$ such that:
1. $G_{\mathcal{D}\psi} = \mathbb{Z}_m \otimes I_{[n-m]}$ (`zPrefixSubmodule m n`),
2. Every $g \in \mathbb{Z}_m \otimes I_{[n-m]}$ has expectation $+1$ on $\mathcal{D}|\psi\rangle$,
3. $\mathcal{D} \Pi_\psi \mathcal{D}^\dagger = |0\rangle\langle 0|^{\otimes m} \otimes I_{[n-m]}$
   (Eq. (261)),
4. There exists a unit $(n-m)$-qubit state $|\phi\rangle$ such that
   $\mathcal{D}|\psi\rangle = |0\rangle^{\otimes m} \otimes |\phi\rangle$, i.e.,
   $|\psi\rangle = \mathcal{D}^\dagger(|0\rangle^{\otimes m} \otimes |\phi\rangle)$ (Eq. (263)). -/
theorem exists_diagonalizer {n : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1) :
    let m := Module.finrank (ZMod 2) (stabilizerGroup ψ hψ)
    let hm : m ≤ n := finrank_stabilizerGroup_le ψ hψ
    ∃ (L : List (CliffordGate n)) (φ : Qubits (n - m)),
      let D := evalCliffordCircuit L
      let ψ' := unitaryEquiv D.1 ψ
      let hψ' : ‖ψ'‖ = 1 := by rw [(unitaryEquiv D.1).norm_map, hψ]
      L.length ≤ m * (3 * n + 2) ∧
      ‖φ‖ = 1 ∧
      stabilizerGroup ψ' hψ' = zPrefixSubmodule m n ∧
      (∀ g ∈ zPrefixSubmodule m n, pauliExpect ψ' g = 1) ∧
      (D.1 : Matrix _ _ ℂ) * stabilizerProj ψ hψ * (D.1 : Matrix _ _ ℂ)ᴴ = zeroPrefixProj m n ∧
      ψ' = zeroPadState hm φ ∧
      ψ = unitaryEquiv D.1⁻¹ (zeroPadState hm φ) := by
  intro m hm
  obtain ⟨L, hLlen, hLz⟩ := exists_partial_diagonalizer hψ m le_rfl
  let D := evalCliffordCircuit L
  let ψ' := unitaryEquiv D.1 ψ
  have hψ' : ‖ψ'‖ = 1 := by rw [(unitaryEquiv D.1).norm_map, hψ]
  have hfin : Module.finrank (ZMod 2) (stabilizerGroup ψ' hψ') = m :=
    finrank_stabilizerGroup_clifford D hψ
  -- Every `g ∈ zPrefixSubmodule m n` has `pauliExpect ψ' g = 1`.
  obtain ⟨φ, hφ_norm, hφ_eq⟩ := eq_zeroPadState_of_zGen_expect_one hm hψ' hLz
  have hAllOne : ∀ g ∈ zPrefixSubmodule m n, pauliExpect ψ' g = 1 := by
    intro g hg
    have hg' := mem_zPrefixSubmodule_iff.mp hg
    have hmv : pauliMat g *ᵥ ψ'.ofLp = ψ'.ofLp := by
      ext x
      rw [mulVec, dotProduct, Finset.sum_eq_single x]
      · have hy0 : yCount g = 0 := by
          rw [show g = (0, g.2) from Prod.ext hg'.1 rfl]; exact yCount_zero_fst _
        rw [pauliMat_apply, hg'.1, vecToBool_zero, add_zero, hy0, pow_zero, one_mul]
        simp only [↓reduceIte, hφ_eq, zeroPadState_apply]
        by_cases h0 : ∀ i : Fin n, i.1 < m → x i = false
        · have hdot : vecToBool g.2 ⬝ᵥ x = false := by
            rw [dotProduct]
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            by_cases hi : i.1 < m
            · simp [h0 i hi, Bool.mul_eq_and]; rfl
            · simp [vecToBool_apply, hg'.2 i (Nat.le_of_not_lt hi), zmodToBool_zero,
                Bool.mul_eq_and]; rfl
          rw [hdot, signVal_false, Complex.ofReal_one, one_mul]
        · simp [h0]
      · intro z _ hzx
        rw [pauliMat_apply, hg'.1, vecToBool_zero, add_zero]
        simp [hzx]
      · intro h; exact absurd (Finset.mem_univ x) h
    have hi := trace_pauliMat_mul_pureState_eq_inner ψ' g
    rw [trace_pauliMat_mul_pureState] at hi
    have heqU : unitaryEquiv ⟨pauliMat g, pauliMat_mem_unitaryGroup g⟩ ψ' = ψ' :=
      WithLp.ofLp_injective _ hmv
    rw [heqU, inner_self_eq_norm_sq_to_K, hψ'] at hi
    norm_num at hi
    exact_mod_cast hi
  have hsub : zPrefixSubmodule m n ≤ stabilizerGroup ψ' hψ' := fun g hg ↦ by
    rw [mem_stabilizerGroup_iff, hAllOne g hg, abs_one]
  have hGeq : stabilizerGroup ψ' hψ' = zPrefixSubmodule m n :=
    (Submodule.eq_of_le_of_finrank_eq hsub (by rw [finrank_zPrefixSubmodule hm, hfin])).symm
  -- Conjugating `stabilizerProj ψ hψ` by `D` gives `stabilizerProj ψ' hψ' = zeroPrefixProj m n`.
  have hProjConj : (D.1 : Matrix _ _ ℂ) * stabilizerProj ψ hψ * (D.1 : Matrix _ _ ℂ)ᴴ =
      stabilizerProj ψ' hψ' := by
    classical
    have hcard : Nat.card (stabilizerGroup ψ hψ) = Nat.card (stabilizerGroup ψ' hψ') := by
      rw [natCard_submodule_pauliLabel, natCard_submodule_pauliLabel, hfin]
    rw [stabilizerProj_eq_avg, stabilizerProj_eq_avg, hcard, Matrix.mul_smul, Matrix.smul_mul,
      Finset.mul_sum, Finset.sum_mul]
    congr 1
    let e := cliffordConjLinearEquiv D
    refine Finset.sum_nbij (fun g ↦ e.symm g) ?_ ?_ ?_ ?_
    · intro g hg
      rw [mem_stabilizerFinset_iff hψ] at hg
      rw [mem_stabilizerFinset_iff hψ', mem_stabilizerGroup_clifford D hψ]
      have hre : cliffordConjLabel D (e.symm g) = g := by
        rw [← cliffordConjLinearEquiv_apply D]; exact e.apply_symm_apply g
      rw [hre]; exact hg
    · intro g₁ _ g₂ _ h; exact e.symm.injective h
    · intro p hp
      rw [Finset.mem_coe, mem_stabilizerFinset_iff hψ', mem_stabilizerGroup_clifford D hψ] at hp
      refine ⟨e p, ?_, e.symm_apply_apply p⟩
      rw [Finset.mem_coe, mem_stabilizerFinset_iff hψ]
      simpa [e] using hp
    · intro g _
      have hre : cliffordConjLabel D (e.symm g) = g := by
        rw [← cliffordConjLinearEquiv_apply D]; exact e.apply_symm_apply g
      have hconj := cliffordConj_eq D (e.symm g)
      rw [hre] at hconj
      have hUU' : D.1.val * D.1.valᴴ = 1 := by
        simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp D.1.2
      have hfwd : (D.1 : Matrix _ _ ℂ) * pauliMat g * (D.1 : Matrix _ _ ℂ)ᴴ =
          (cliffordConjSign D (e.symm g) : ℂ) • pauliMat (e.symm g) := by
        have hs2 : (cliffordConjSign D (e.symm g) : ℂ) * (cliffordConjSign D (e.symm g) : ℂ) =
          1 := by
          rcases cliffordConjSign_eq_pm_one D (e.symm g) with h | h <;> simp [h]
        have h1 := congrArg (fun M ↦ (D.1 : Matrix _ _ ℂ) * M * (D.1 : Matrix _ _ ℂ)ᴴ) hconj
        have hcancel : (D.1 : Matrix _ _ ℂ) *
            ((D.1 : Matrix _ _ ℂ)ᴴ * pauliMat (e.symm g) * (D.1 : Matrix _ _ ℂ)) *
            (D.1 : Matrix _ _ ℂ)ᴴ = pauliMat (e.symm g) := by
          calc _ = ((D.1 : Matrix _ _ ℂ) * (D.1 : Matrix _ _ ℂ)ᴴ) * pauliMat (e.symm g) *
                  ((D.1 : Matrix _ _ ℂ) * (D.1 : Matrix _ _ ℂ)ᴴ) := by simp only [Matrix.mul_assoc]
            _ = pauliMat (e.symm g) := by rw [hUU', one_mul, mul_one]
        rw [hcancel, Matrix.mul_smul, Matrix.smul_mul] at h1
        have h2 := congrArg ((cliffordConjSign D (e.symm g) : ℂ) • ·) h1
        rw [smul_smul, hs2, one_smul] at h2
        exact h2.symm
      rw [Matrix.mul_smul, Matrix.smul_mul, hfwd, smul_smul,
        pauliExpect_clifford D ψ (e.symm g), hre, Complex.ofReal_mul, mul_comm]
  have hProjEq : stabilizerProj ψ' hψ' = zeroPrefixProj m n := by
    rw [zeroPrefixProj_eq_avg_zPrefix hm, stabilizerProj_eq_avg, natCard_submodule_pauliLabel, hfin,
      Nat.cast_pow, Nat.cast_ofNat]
    congr 1
    have hfinEq : stabilizerFinset ψ' hψ' = zPrefixFinset m n := by
      ext g
      rw [mem_stabilizerFinset_iff hψ', hGeq]
      classical
      simp [zPrefixFinset]
    rw [hfinEq]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    have hg' : g ∈ zPrefixSubmodule m n := by classical simpa [zPrefixFinset] using hg
    rw [hAllOne g hg', Complex.ofReal_one, one_smul]
  have hψ_inv : ψ = unitaryEquiv D.1⁻¹ (zeroPadState hm φ) := by
    rw [← hφ_eq, ← unitaryEquiv_mul, inv_mul_cancel, unitaryEquiv_one]
  exact ⟨L, φ, hLlen, hφ_norm, hGeq, hAllOne, hProjConj.trans hProjEq, hφ_eq, hψ_inv⟩

/-! ### Stabilizer states and Appendix A.1 equivalence (L380–392) -/

/-- A stabilizer state on `n` qubits: $|\sigma\rangle = C |0\rangle^{\otimes n}$ for some
Clifford unitary $C \in \mathcal{C}_n$ (Appendix A.1, L384). -/
@[expose] def IsStabilizerState {n : ℕ} (σ : Qubits n) : Prop :=
  ∃ C : cliffordGroup n, σ = unitaryEquiv C.1 (ket (0 : Fin n → Bool))

theorem norm_of_isStabilizerState {n : ℕ} {σ : Qubits n} (hσ : IsStabilizerState σ) :
    ‖σ‖ = 1 := by
  obtain ⟨C, rfl⟩ := hσ
  rw [(unitaryEquiv C.1).norm_map, norm_ket]

/-- The computational basis state $|0\rangle^{\otimes n}$ has stabilizer group of size $2^n$. -/
theorem natCard_stabilizerGroup_ket_zero (n : ℕ) :
    Nat.card (stabilizerGroup (ket (0 : Fin n → Bool)) (norm_ket 0)) = 2 ^ n := by
  have hZ : ∀ p ∈ zPrefixSubmodule n n, pauliExpect (ket (0 : Fin n → Bool)) p = 1 := by
    intro p hp
    have hp' := mem_zPrefixSubmodule_iff.mp hp
    have hmv : pauliMat p *ᵥ (ket (0 : Fin n → Bool)).ofLp = (ket (0 : Fin n → Bool)).ofLp := by
      ext x
      rw [mulVec, dotProduct, Finset.sum_eq_single 0]
      · have hy0 : yCount p = 0 := by
          rw [show p = (0, p.2) from Prod.ext hp'.1 rfl]; exact yCount_zero_fst _
        simp only [ket_apply, ↓reduceIte, mul_one, pauliMat_apply, hp'.1, vecToBool_zero, add_zero,
          hy0, pow_zero, one_mul]
        by_cases hx : x = 0
        · subst hx; simp [show signVal (0 : Bool) = 1 from signVal_false]
        · simp [hx, Ne.symm hx]
      · intro z _ hz; simp [ket_apply, hz]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hi := trace_pauliMat_mul_pureState_eq_inner (ket (0 : Fin n → Bool)) p
    rw [trace_pauliMat_mul_pureState] at hi
    have hU : unitaryEquiv ⟨pauliMat p, pauliMat_mem_unitaryGroup p⟩ (ket 0) = ket 0 :=
      WithLp.ofLp_injective _ hmv
    rw [hU, inner_self_eq_norm_sq_to_K, norm_ket] at hi
    norm_num at hi
    exact_mod_cast hi
  have hsub : zPrefixSubmodule n n ≤ stabilizerGroup (ket (0 : Fin n → Bool)) (norm_ket 0) :=
    fun p hp ↦ by rw [mem_stabilizerGroup_iff, hZ p hp, abs_one]
  have hle := finrank_stabilizerGroup_le (ket (0 : Fin n → Bool)) (norm_ket 0)
  have hge : n ≤ Module.finrank (ZMod 2)
      (stabilizerGroup (ket (0 : Fin n → Bool)) (norm_ket 0)) := by
    calc n = Module.finrank (ZMod 2) (zPrefixSubmodule n n) :=
          (finrank_zPrefixSubmodule (le_refl n)).symm
      _ ≤ _ := Submodule.finrank_mono hsub
  rw [natCard_submodule_pauliLabel, le_antisymm hle hge]

/-- **Equivalence of stabilizer state definitions** (Appendix A.1, L380–384):
a unit state $|\sigma\rangle$ is a stabilizer state ($|\sigma\rangle = C|0\rangle^{\otimes n}$
for some $C \in \mathcal{C}_n$) iff $|G_\sigma| = 2^n$. -/
theorem isStabilizerState_iff_card_stabilizerGroup {n : ℕ} {σ : Qubits n} (hσ : ‖σ‖ = 1) :
    IsStabilizerState σ ↔ Nat.card (stabilizerGroup σ hσ) = 2 ^ n := by
  constructor
  · rintro ⟨C, rfl⟩
    rw [natCard_submodule_pauliLabel, finrank_stabilizerGroup_clifford C (norm_ket 0),
      ← natCard_submodule_pauliLabel, natCard_stabilizerGroup_ket_zero]
  · intro hcard
    have hm : Module.finrank (ZMod 2) (stabilizerGroup σ hσ) = n := by
      rw [natCard_submodule_pauliLabel] at hcard
      exact Nat.pow_right_injective (by norm_num) hcard
    obtain ⟨L, φ, _, hφ_norm, _, _, _, hφ_eq, hσ_inv⟩ := exists_diagonalizer hσ
    let D := evalCliffordCircuit L
    let c : ℂ := φ.ofLp (fun j ↦ absurd j.2 (by omega))
    have hc_norm : ‖c‖ = 1 := by
      have hsq : ‖φ‖ ^ 2 = ‖c‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have : Unique (Fin (n - Module.finrank (ZMod 2) (stabilizerGroup σ hσ)) → Bool) :=
          ⟨⟨fun j ↦ absurd j.2 (by omega)⟩, fun f ↦ funext fun j ↦ absurd j.2 (by omega)⟩
        rw [Fintype.sum_unique]
        exact congrArg (fun f ↦ ‖φ.ofLp f‖ ^ 2) (funext fun j ↦ absurd j.2 (by omega))
      rw [hφ_norm] at hsq
      nlinarith [norm_nonneg c]
    have hc_unit : c * star c = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc_norm]
      norm_num
    let phaseU : cliffordGroup n :=
      ⟨⟨c • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ), by
        rw [Matrix.mem_unitaryGroup_iff]
        change (c • 1) * (c • 1)ᴴ = 1
        rw [conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, one_mul,
          smul_smul, hc_unit, one_smul]⟩, scalar_mem_cliffordGroup c hc_unit⟩
    refine ⟨D⁻¹ * phaseU, ?_⟩
    rw [Subgroup.coe_mul, unitaryEquiv_mul, Subgroup.coe_inv]
    rw [hσ_inv]
    congr 1
    ext x
    simp only [zeroPadState_apply, unitaryEquiv_apply, phaseU, mulVec, dotProduct,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ket_apply]
    rw [Finset.sum_eq_single 0]
    · by_cases hx0 : x = 0
      · subst hx0
        have hall : ∀ i : Fin n, i.1 < Module.finrank (ZMod 2) (stabilizerGroup σ hσ) →
            (0 : Fin n → Bool) i = false := fun _ _ ↦ rfl
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hall hn)]
        simp only [↓reduceIte, mul_one, c]
        exact congrArg φ.ofLp (funext fun j ↦ absurd j.2 (by omega))
      · have hnot : ¬(∀ i : Fin n, i.1 < Module.finrank (ZMod 2) (stabilizerGroup σ hσ) →
            x i = false) := by
          intro hall; apply hx0; ext i
          exact hall i (by omega)
        simp [hnot, hx0]
    · intro z _ hz; simp [hz]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- For a stabilizer state $\sigma$, every Pauli expectation value lies in $\{-1, 0, 1\}$. -/
theorem pauliExpect_mem_neg_one_zero_one_of_isStabilizerState {n : ℕ} {σ : Qubits n}
    (hσ : IsStabilizerState σ) (p : PauliLabel n) :
    pauliExpect σ p = -1 ∨ pauliExpect σ p = 0 ∨ pauliExpect σ p = 1 := by
  have hnorm := norm_of_isStabilizerState hσ
  by_cases hp : pauliExpect σ p = 0
  · exact Or.inr (Or.inl hp)
  · have hortho := mem_sympOrtho_stabilizerGroup_of_pauliExpect_ne_zero hnorm hp
    have hcard := (isStabilizerState_iff_card_stabilizerGroup hnorm).mp hσ
    have hfin : Module.finrank (ZMod 2) (stabilizerGroup σ hnorm) = n := by
      rw [natCard_submodule_pauliLabel] at hcard
      exact Nat.pow_right_injective (by norm_num) hcard
    have heq : sympOrtho (stabilizerGroup σ hnorm) = stabilizerGroup σ hnorm := by
      have hle := stabilizerGroup_isotropic σ hnorm
      have hsum := finrank_add_finrank_sympOrtho (stabilizerGroup σ hnorm)
      exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
    have hmem : p ∈ stabilizerGroup σ hnorm := heq ▸ hortho
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp (mem_stabilizerGroup_iff hnorm |>.mp hmem) with
      h1 | hm1
    · exact Or.inr (Or.inr h1)
    · exact Or.inl hm1

/-- Pauli expansion of a stabilizer state (Appendix A.1, Eq. (386)):
$\sigma = \frac{1}{d} \sum_{P \in G_\sigma} \sigma_P P$. -/
theorem pureState_stabilizer_eq_sum {n : ℕ} {σ : Qubits n} (hσ : IsStabilizerState σ) :
    pureState σ = ((2 ^ n : ℂ)⁻¹) •
      ∑ p ∈ stabilizerFinset σ (norm_of_isStabilizerState hσ),
        (pauliExpect σ p : ℂ) • pauliMat p := by
  have hnorm := norm_of_isStabilizerState hσ
  have hcard := (isStabilizerState_iff_card_stabilizerGroup hnorm).mp hσ
  have hfin : Module.finrank (ZMod 2) (stabilizerGroup σ hnorm) = n := by
    rw [natCard_submodule_pauliLabel] at hcard
    exact Nat.pow_right_injective (by norm_num) hcard
  have heq : sympOrtho (stabilizerGroup σ hnorm) = stabilizerGroup σ hnorm := by
    have hle := stabilizerGroup_isotropic σ hnorm
    have hsum := finrank_add_finrank_sympOrtho (stabilizerGroup σ hnorm)
    exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
  rw [eq_sum_trace_pauliMat (pureState σ)]
  congr 1
  simp_rw [trace_pauliMat_mul_pureState]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun p _ hpnot ↦ ?_
  have hzero : pauliExpect σ p = 0 := by
    by_contra hne
    have hortho := mem_sympOrtho_stabilizerGroup_of_pauliExpect_ne_zero hnorm hne
    rw [heq] at hortho
    exact hpnot ((mem_stabilizerFinset_iff hnorm).mpr hortho)
  simp [hzero]

/-- Product-of-generators expansion of a stabilizer state (Appendix A.1, Eq. (390)):
$\sigma = \prod_{j=1}^n \frac{I + \phi_{g_j} g_j}{2}$. -/
theorem pureState_stabilizer_eq_prod {n : ℕ} {σ : Qubits n} (hσ : IsStabilizerState σ)
    (b : Module.Basis (Fin n) (ZMod 2) (stabilizerGroup σ (norm_of_isStabilizerState hσ))) :
    pureState σ = ((2 ^ n : ℂ)⁻¹) •
      (List.finRange n).foldr
        (fun j acc ↦ (1 + (pauliExpect σ (b j).1 : ℂ) • pauliMat (b j).1) * acc) 1 := by
  have hnorm := norm_of_isStabilizerState hσ
  rw [prod_one_add_generator_eq hnorm b, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero n (by norm_num)), one_smul, stabilizerProj_eq_avg,
    (isStabilizerState_iff_card_stabilizerGroup hnorm).mp hσ, Nat.cast_pow, Nat.cast_ofNat]
  exact pureState_stabilizer_eq_sum hσ

end Papers.arxiv_2305_15398

