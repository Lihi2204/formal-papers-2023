module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domenico Cantone, Simone Faro, Arianna
   Pavone, Caterina Viola, "Longest Common Substring and Longest Palindromic Substring in
   $\tilde{\mathcal{O}}(\sqrt{n})$ Time", arXiv:2309.01250, https://arxiv.org/abs/2309.01250.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01250.FpmCircuit
public import Papers.arxiv_2309_01250.SfcCircuit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Quantum Oracles $U_\psi$, $U_\varphi$, and $U_\rho$

This module constructs all three quantum oracles of `arXiv:2309.01250` over the elementary gate
set `{H, X, Z, CNOT, Toffoli}` together with their phase-kickback versions, exact basis actions,
and `O(log² n + log n · log w)` depth bounds:

- `uPsiCircuit` & `pPsiCircuit` ($U_\psi$, Section 4.1, Fig. 3, `main.tex:423-448`): `ROT ; SFC ;
  ROT†`, computing `psiPred x y j d` in depth `≤ 76 p² + 4 p ⌈log₂ w⌉ + 280 p + 2 ⌈log₂ w⌉ + 223`.
- `uPhiCircuit` & `pPhiCircuit` (repaired $U_\varphi$, Section 4.2, `main.tex:515-540`): uses
  leftward `ROT† |i⟩` on both strings before `FPM`, computing `phiPred x y i j d` in depth
  `≤ 12 p² + 12 p ⌈log₂ w⌉ + 58 p + 2 ⌈log₂ w⌉ + 23`.
- `uPhiFig5Circuit` (literal Fig. 5, `main.tex:520-540`, Discrepancy #3): uses rightward `ROT |i⟩`
  and computes `phiPred x y ((2^p - i % 2^p) % 2^p) j d` instead of `phiPred x y i j d`.
- `uRhoCircuit` & `pRhoCircuit` ($U_\rho$, Section 5, `main.tex:566-577`): `ROT† |i⟩ ; revCopy ;
  ROT |d⟩ ; FPM ; uncompute`, computing `rhoPred x i d` in depth
  `≤ 8 p² + 8 p ⌈log₂ w⌉ + 42 p + 2 ⌈log₂ w⌉ + 25 = O(log² n + log n · log w)`.
-/

namespace Papers.arxiv_2309_01250

open Cslib.Quantum

public section

/-! ### Shared Logarithmic Depth and Modular Arithmetic Helpers -/

theorem clog_two_pow_mul_add_one_le (p w : ℕ) (hw : 1 ≤ w) :
    Nat.clog 2 (2 ^ p * w + 1) ≤ p + Nat.clog 2 w + 1 := by
  rw [Nat.clog_le_iff_le_pow (by omega)]
  have hw_le : w ≤ 2 ^ Nat.clog 2 w := Nat.le_pow_clog (by omega) w
  have hp1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  have h1 : 1 ≤ 2 ^ p * w := Nat.mul_pos hp1 hw
  calc 2 ^ p * w + 1 ≤ 2 ^ p * w + 2 ^ p * w := by omega
    _ = 2 ^ p * (2 * w) := by ring
    _ ≤ 2 ^ p * (2 * 2 ^ Nat.clog 2 w) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hw_le)
    _ = 2 ^ (p + Nat.clog 2 w + 1) := by rw [pow_add, pow_add, pow_one]; ring

theorem depth_rotCircuit_poly_le {m p w : ℕ} (hw : 1 ≤ w) (sh : Fin p ↪ Fin m)
    (str anc : Fin (2 ^ p * w) ↪ Fin m)
    (hss : Disjoint (Finset.univ.image sh) (Finset.univ.image str))
    (hsa : Disjoint (Finset.univ.image sh) (Finset.univ.image anc))
    (hsta : Disjoint (Finset.univ.image str) (Finset.univ.image anc)) :
    (rotCircuit sh str anc hss hsa hsta).depth ≤
      2 * p ^ 2 + 2 * p * Nat.clog 2 w + 8 * p := by
  have h1 := depth_rotCircuit_le sh str anc hss hsa hsta
  have h2 := clog_two_pow_mul_add_one_le p w hw
  have h3 : p * (2 * Nat.clog 2 (2 ^ p * w + 1) + 6) ≤ p * (2 * (p + Nat.clog 2 w + 1) + 6) :=
    Nat.mul_le_mul_left p (by omega)
  have h4 : p * (2 * (p + Nat.clog 2 w + 1) + 6) = 2 * p ^ 2 + 2 * p * Nat.clog 2 w + 8 * p := by
    ring
  omega

private theorem readStr_eq_of_eq_on {m p w : ℕ} {x y : Fin m → Bool}
    {str : Fin (2 ^ p * w) ↪ Fin m}
    (h : ∀ j ∈ Finset.univ.image str, y j = x j) :
    readStr y str = readStr x str := by
  funext k c
  exact h _ (image_embRow_subset str k (Finset.mem_image_of_mem _ (Finset.mem_univ c)))

private theorem ne_of_notMem_image {m k : ℕ} {e : Fin k ↪ Fin m} {w : Fin m}
    (hw : w ∉ Finset.univ.image e) (i : Fin k) : e i ≠ w :=
  fun h ↦ hw (h ▸ Finset.mem_image_of_mem e (Finset.mem_univ i))

private theorem decodeBits_embSlice_zero_eq_mod {m p : ℕ} (x : Fin m → Bool)
    (dReg : Fin (p + 1) ↪ Fin m) :
    decodeBits (x ∘ embSlice (B := p) dReg 0 (by omega)) = decodeBits (x ∘ dReg) % 2 ^ p := by
  have hfull : decodeBits (x ∘ dReg) =
      decodeBits (x ∘ embSlice (B := p) dReg 0 (by omega)) +
        if x (dReg ⟨p, Nat.lt_succ_self p⟩) then 2 ^ p else 0 := by
    rw [decodeBits_succ]
    congr 1
    congr 1
    funext i
    simp [embSlice_apply]
    rfl
  have hlt : decodeBits (x ∘ embSlice (B := p) dReg 0 (by omega)) < 2 ^ p := decodeBits_lt _
  rw [hfull]
  cases x (dReg ⟨p, Nat.lt_succ_self p⟩)
  · simp [Nat.mod_eq_of_lt hlt]
  · simp [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]

/-! ### Oracle $U_\psi$ (Section 4.1, Fig. 3, `main.tex:423-448`) -/

/-- Total scratch ancillas for `uPsiCircuit` (`rotAnc` + `sfcAnc`). -/
def uPsiAncSize (p w : ℕ) : ℕ := 2 ^ p * w + sfcAncSize p w

/-- **Oracle $U_\psi$** (`arXiv:2309.01250`, Section 4.1, Fig. 3, `main.tex:423-448`):
`ROT |j⟩|x⟩ ; SFC ; ROT† |j⟩|x⟩`, cleanly XORing `psiPred x y j d` into `out` (for `d ≤ 2^p`)
and restoring all other registers and ancillas. -/
noncomputable def uPsiCircuit {m p w : ℕ} (hw : 1 ≤ w)
    (jReg : Fin p ↪ Fin m) (xStr yStr : Fin (2 ^ p * w) ↪ Fin m)
    (dReg : Fin (p + 1) ↪ Fin m) (out : Fin m)
    (anc : Fin (uPsiAncSize p w) ↪ Fin m)
    (hjx : Disjoint (Finset.univ.image jReg) (Finset.univ.image xStr))
    (hjy : Disjoint (Finset.univ.image jReg) (Finset.univ.image yStr))
    (hjd : Disjoint (Finset.univ.image jReg) (Finset.univ.image dReg))
    (hjo : out ∉ Finset.univ.image jReg)
    (hja : Disjoint (Finset.univ.image jReg) (Finset.univ.image anc))
    (hxy : Disjoint (Finset.univ.image xStr) (Finset.univ.image yStr))
    (hxd : Disjoint (Finset.univ.image xStr) (Finset.univ.image dReg))
    (hxo : out ∉ Finset.univ.image xStr)
    (hxa : Disjoint (Finset.univ.image xStr) (Finset.univ.image anc))
    (hyd : Disjoint (Finset.univ.image yStr) (Finset.univ.image dReg))
    (hyo : out ∉ Finset.univ.image yStr)
    (hya : Disjoint (Finset.univ.image yStr) (Finset.univ.image anc))
    (hdo : out ∉ Finset.univ.image dReg)
    (hda : Disjoint (Finset.univ.image dReg) (Finset.univ.image anc))
    (hao : out ∉ Finset.univ.image anc) : LayeredCircuit m :=
  let rotAnc : Fin (2 ^ p * w) ↪ Fin m := embSlice anc 0 (by dsimp only [uPsiAncSize]; omega)
  let sfcAnc : Fin (sfcAncSize p w) ↪ Fin m :=
    embSlice anc (2 ^ p * w) (by dsimp only [uPsiAncSize]; omega)
  let cRot := rotCircuit jReg xStr rotAnc hjx
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hja)
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hxa)
  let cSfc := sfcCircuit hw xStr yStr dReg out sfcAnc hxy hxd
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hxa) hyd
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hya)
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hda)
    hxo hyo hdo (fun hm ↦ hao (image_embSlice_subset anc _ _ hm))
  let _ := hjy; let _ := hjd; let _ := hjo
  LayeredCircuit.seq cRot (LayeredCircuit.seq cSfc cRot.inv)

/-- Depth bound of `uPsiCircuit`: `O(log² n + log n · log w)`. -/
theorem depth_uPsiCircuit_le {m p w : ℕ} (hw : 1 ≤ w)
    (jReg : Fin p ↪ Fin m) (xStr yStr : Fin (2 ^ p * w) ↪ Fin m)
    (dReg : Fin (p + 1) ↪ Fin m) (out : Fin m)
    (anc : Fin (uPsiAncSize p w) ↪ Fin m)
    (hjx : Disjoint (Finset.univ.image jReg) (Finset.univ.image xStr))
    (hjy : Disjoint (Finset.univ.image jReg) (Finset.univ.image yStr))
    (hjd : Disjoint (Finset.univ.image jReg) (Finset.univ.image dReg))
    (hjo : out ∉ Finset.univ.image jReg)
    (hja : Disjoint (Finset.univ.image jReg) (Finset.univ.image anc))
    (hxy : Disjoint (Finset.univ.image xStr) (Finset.univ.image yStr))
    (hxd : Disjoint (Finset.univ.image xStr) (Finset.univ.image dReg))
    (hxo : out ∉ Finset.univ.image xStr)
    (hxa : Disjoint (Finset.univ.image xStr) (Finset.univ.image anc))
    (hyd : Disjoint (Finset.univ.image yStr) (Finset.univ.image dReg))
    (hyo : out ∉ Finset.univ.image yStr)
    (hya : Disjoint (Finset.univ.image yStr) (Finset.univ.image anc))
    (hdo : out ∉ Finset.univ.image dReg)
    (hda : Disjoint (Finset.univ.image dReg) (Finset.univ.image anc))
    (hao : out ∉ Finset.univ.image anc) :
    (uPsiCircuit hw jReg xStr yStr dReg out anc hjx hjy hjd hjo hja hxy hxd hxo hxa
      hyd hyo hya hdo hda hao).depth ≤
      76 * p ^ 2 + 4 * p * Nat.clog 2 w + 280 * p + 2 * Nat.clog 2 w + 223 := by
  simp only [uPsiCircuit, LayeredCircuit.depth_seq, LayeredCircuit.depth_inv]
  have h1 := depth_rotCircuit_poly_le hw jReg xStr
    (embSlice anc 0 (by dsimp only [uPsiAncSize]; omega)) hjx
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hja)
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hxa)
  have h2 := depth_sfcCircuit_le hw xStr yStr dReg out
    (embSlice anc (2 ^ p * w) (by dsimp only [uPsiAncSize]; omega)) hxy hxd
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hxa) hyd
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hya)
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hda)
    hxo hyo hdo (fun hm ↦ hao (image_embSlice_subset anc _ _ hm))
  linarith

/-- Exact computational-basis action of `uPsiCircuit` ($U_\psi$). -/
theorem eval_uPsiCircuit_ket {m p w : ℕ} (hw : 1 ≤ w)
    (jReg : Fin p ↪ Fin m) (xStr yStr : Fin (2 ^ p * w) ↪ Fin m)
    (dReg : Fin (p + 1) ↪ Fin m) (out : Fin m)
    (anc : Fin (uPsiAncSize p w) ↪ Fin m)
    (hjx : Disjoint (Finset.univ.image jReg) (Finset.univ.image xStr))
    (hjy : Disjoint (Finset.univ.image jReg) (Finset.univ.image yStr))
    (hjd : Disjoint (Finset.univ.image jReg) (Finset.univ.image dReg))
    (hjo : out ∉ Finset.univ.image jReg)
    (hja : Disjoint (Finset.univ.image jReg) (Finset.univ.image anc))
    (hxy : Disjoint (Finset.univ.image xStr) (Finset.univ.image yStr))
    (hxd : Disjoint (Finset.univ.image xStr) (Finset.univ.image dReg))
    (hxo : out ∉ Finset.univ.image xStr)
    (hxa : Disjoint (Finset.univ.image xStr) (Finset.univ.image anc))
    (hyd : Disjoint (Finset.univ.image yStr) (Finset.univ.image dReg))
    (hyo : out ∉ Finset.univ.image yStr)
    (hya : Disjoint (Finset.univ.image yStr) (Finset.univ.image anc))
    (hdo : out ∉ Finset.univ.image dReg)
    (hda : Disjoint (Finset.univ.image dReg) (Finset.univ.image anc))
    (hao : out ∉ Finset.univ.image anc)
    (x : Fin m → Bool) (hclean : ∀ i : Fin (uPsiAncSize p w), x (anc i) = false)
    (hd : decodeBits (x ∘ dReg) ≤ 2 ^ p) :
    (uPsiCircuit hw jReg xStr yStr dReg out anc hjx hjy hjd hjo hja hxy hxd hxo hxa
      hyd hyo hya hdo hda hao).eval (ket x) =
      ket (Function.update x out (x out ^^
        psiPred (readStr x xStr) (readStr x yStr) (decodeBits (x ∘ jReg))
          (decodeBits (x ∘ dReg)))) := by
  let rotAnc : Fin (2 ^ p * w) ↪ Fin m := embSlice anc 0 (by dsimp only [uPsiAncSize]; omega)
  let sfcAnc : Fin (sfcAncSize p w) ↪ Fin m :=
    embSlice anc (2 ^ p * w) (by dsimp only [uPsiAncSize]; omega)
  let cRot := rotCircuit jReg xStr rotAnc hjx
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hja)
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hxa)
  obtain ⟨y, hy_eval, hy_off, hy_rot⟩ := eval_rotCircuit_ket jReg xStr rotAnc hjx
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hja)
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hxa)
    x (fun i ↦ by rw [embSlice_apply]; exact hclean _)
  have hy_cleanS : ∀ i : Fin (sfcAncSize p w), y (sfcAnc i) = false := fun i ↦ by
    rw [hy_off _ fun hm ↦ Finset.disjoint_left.mp hxa hm
          (image_embSlice_subset anc _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
      embSlice_apply, hclean _]
  have hy_d : y ∘ dReg = x ∘ dReg := funext fun i ↦
    hy_off _ fun hm ↦ Finset.disjoint_left.mp hxd hm (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hy_y : readStr y yStr = readStr x yStr := readStr_eq_of_eq_on fun j hj ↦
    hy_off j fun hm ↦ Finset.disjoint_left.mp hxy hm hj
  have hout_not : out ∉ cRot.wireSet := by
    intro hm
    have hs := wireSet_rotCircuit_subset jReg xStr rotAnc hjx
      (Disjoint.mono_right (image_embSlice_subset anc _ _) hja)
      (Disjoint.mono_right (image_embSlice_subset anc _ _) hxa) hm
    simp only [Finset.mem_union] at hs
    rcases hs with (h | h) | h
    · exact hjo h
    · exact hxo h
    · exact hao (image_embSlice_subset anc _ _ h)
  have hSfc := eval_sfcCircuit_ket hw xStr yStr dReg out sfcAnc hxy hxd
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hxa) hyd
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hya)
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hda)
    hxo hyo hdo (fun hm ↦ hao (image_embSlice_subset anc _ _ hm)) y hy_cleanS (by rwa [hy_d])
  rw [hy_rot, hy_y, hy_d, ← psiPred_eq_zero_rotRight] at hSfc
  have ⟨hupd, hyo_eq⟩ := eval_ket_update_of_notMem_wireSet hout_not hy_eval
    (x out ^^ psiPred (readStr x xStr) (readStr x yStr) (decodeBits (x ∘ jReg))
      (decodeBits (x ∘ dReg)))
  dsimp only [uPsiCircuit]
  simp only [LayeredCircuit.eval_seq]
  rw [hy_eval, hSfc, hyo_eq, ← hupd, LayeredCircuit.eval_inv_eval]

/-- Phase-kickback oracle $P_\psi$ (`depth = uPsiCircuit.depth + 4`). -/
noncomputable def pPsiCircuit {m p w : ℕ} (hw : 1 ≤ w)
    (jReg : Fin p ↪ Fin m) (xStr yStr : Fin (2 ^ p * w) ↪ Fin m)
    (dReg : Fin (p + 1) ↪ Fin m) (out : Fin m)
    (anc : Fin (uPsiAncSize p w) ↪ Fin m)
    (hjx : Disjoint (Finset.univ.image jReg) (Finset.univ.image xStr))
    (hjy : Disjoint (Finset.univ.image jReg) (Finset.univ.image yStr))
    (hjd : Disjoint (Finset.univ.image jReg) (Finset.univ.image dReg))
    (hjo : out ∉ Finset.univ.image jReg)
    (hja : Disjoint (Finset.univ.image jReg) (Finset.univ.image anc))
    (hxy : Disjoint (Finset.univ.image xStr) (Finset.univ.image yStr))
    (hxd : Disjoint (Finset.univ.image xStr) (Finset.univ.image dReg))
    (hxo : out ∉ Finset.univ.image xStr)
    (hxa : Disjoint (Finset.univ.image xStr) (Finset.univ.image anc))
    (hyd : Disjoint (Finset.univ.image yStr) (Finset.univ.image dReg))
    (hyo : out ∉ Finset.univ.image yStr)
    (hya : Disjoint (Finset.univ.image yStr) (Finset.univ.image anc))
    (hdo : out ∉ Finset.univ.image dReg)
    (hda : Disjoint (Finset.univ.image dReg) (Finset.univ.image anc))
    (hao : out ∉ Finset.univ.image anc) : LayeredCircuit m :=
  phaseKickback (uPsiCircuit hw jReg xStr yStr dReg out anc hjx hjy hjd hjo hja
    hxy hxd hxo hxa hyd hyo hya hdo hda hao) out

theorem depth_pPsiCircuit_le {m p w : ℕ} (hw : 1 ≤ w)
    (jReg : Fin p ↪ Fin m) (xStr yStr : Fin (2 ^ p * w) ↪ Fin m)
    (dReg : Fin (p + 1) ↪ Fin m) (out : Fin m)
    (anc : Fin (uPsiAncSize p w) ↪ Fin m)
    (hjx : Disjoint (Finset.univ.image jReg) (Finset.univ.image xStr))
    (hjy : Disjoint (Finset.univ.image jReg) (Finset.univ.image yStr))
    (hjd : Disjoint (Finset.univ.image jReg) (Finset.univ.image dReg))
    (hjo : out ∉ Finset.univ.image jReg)
    (hja : Disjoint (Finset.univ.image jReg) (Finset.univ.image anc))
    (hxy : Disjoint (Finset.univ.image xStr) (Finset.univ.image yStr))
    (hxd : Disjoint (Finset.univ.image xStr) (Finset.univ.image dReg))
    (hxo : out ∉ Finset.univ.image xStr)
    (hxa : Disjoint (Finset.univ.image xStr) (Finset.univ.image anc))
    (hyd : Disjoint (Finset.univ.image yStr) (Finset.univ.image dReg))
    (hyo : out ∉ Finset.univ.image yStr)
    (hya : Disjoint (Finset.univ.image yStr) (Finset.univ.image anc))
    (hdo : out ∉ Finset.univ.image dReg)
    (hda : Disjoint (Finset.univ.image dReg) (Finset.univ.image anc))
    (hao : out ∉ Finset.univ.image anc) :
    (pPsiCircuit hw jReg xStr yStr dReg out anc hjx hjy hjd hjo hja hxy hxd hxo hxa
      hyd hyo hya hdo hda hao).depth ≤
      76 * p ^ 2 + 4 * p * Nat.clog 2 w + 280 * p + 2 * Nat.clog 2 w + 227 := by
  simp only [pPsiCircuit, depth_phaseKickback]
  have h := depth_uPsiCircuit_le hw jReg xStr yStr dReg out anc hjx hjy hjd hjo hja
    hxy hxd hxo hxa hyd hyo hya hdo hda hao
  omega

theorem eval_pPsiCircuit_ket {m p w : ℕ} (hw : 1 ≤ w)
    (jReg : Fin p ↪ Fin m) (xStr yStr : Fin (2 ^ p * w) ↪ Fin m)
    (dReg : Fin (p + 1) ↪ Fin m) (out : Fin m)
    (anc : Fin (uPsiAncSize p w) ↪ Fin m)
    (hjx : Disjoint (Finset.univ.image jReg) (Finset.univ.image xStr))
    (hjy : Disjoint (Finset.univ.image jReg) (Finset.univ.image yStr))
    (hjd : Disjoint (Finset.univ.image jReg) (Finset.univ.image dReg))
    (hjo : out ∉ Finset.univ.image jReg)
    (hja : Disjoint (Finset.univ.image jReg) (Finset.univ.image anc))
    (hxy : Disjoint (Finset.univ.image xStr) (Finset.univ.image yStr))
    (hxd : Disjoint (Finset.univ.image xStr) (Finset.univ.image dReg))
    (hxo : out ∉ Finset.univ.image xStr)
    (hxa : Disjoint (Finset.univ.image xStr) (Finset.univ.image anc))
    (hyd : Disjoint (Finset.univ.image yStr) (Finset.univ.image dReg))
    (hyo : out ∉ Finset.univ.image yStr)
    (hya : Disjoint (Finset.univ.image yStr) (Finset.univ.image anc))
    (hdo : out ∉ Finset.univ.image dReg)
    (hda : Disjoint (Finset.univ.image dReg) (Finset.univ.image anc))
    (hao : out ∉ Finset.univ.image anc)
    (x : Fin m → Bool) (hx0 : x out = false)
    (hclean : ∀ i : Fin (uPsiAncSize p w), x (anc i) = false)
    (hd : decodeBits (x ∘ dReg) ≤ 2 ^ p) :
    (pPsiCircuit hw jReg xStr yStr dReg out anc hjx hjy hjd hjo hja hxy hxd hxo hxa
      hyd hyo hya hdo hda hao).eval (ket x) =
      (if psiPred (readStr x xStr) (readStr x yStr) (decodeBits (x ∘ jReg))
            (decodeBits (x ∘ dReg))
        then (-1 : ℂ) else 1) • ket x := by
  refine eval_phaseKickback_ket _ out hx0 fun c ↦ ?_
  have hcl : ∀ i : Fin (uPsiAncSize p w), Function.update x out c (anc i) = false := fun i ↦ by
    rw [Function.update_of_ne (ne_of_notMem_image hao i), hclean i]
  have hd_u : Function.update x out c ∘ dReg = x ∘ dReg := funext fun i ↦ by
    rw [Function.comp_apply, Function.update_of_ne (ne_of_notMem_image hdo i)]; rfl
  have hj_u : Function.update x out c ∘ jReg = x ∘ jReg := funext fun i ↦ by
    rw [Function.comp_apply, Function.update_of_ne (ne_of_notMem_image hjo i)]; rfl
  have hx_u : readStr (Function.update x out c) xStr = readStr x xStr := readStr_eq_of_eq_on
    fun j hj ↦ Function.update_of_ne (fun h : j = out ↦ hxo (h ▸ hj)) _ _
  have hy_u : readStr (Function.update x out c) yStr = readStr x yStr := readStr_eq_of_eq_on
    fun j hj ↦ Function.update_of_ne (fun h : j = out ↦ hyo (h ▸ hj)) _ _
  have hU := eval_uPsiCircuit_ket hw jReg xStr yStr dReg out anc hjx hjy hjd hjo hja
    hxy hxd hxo hxa hyd hyo hya hdo hda hao (Function.update x out c) hcl (by rwa [hd_u])
  simpa [Function.update_idem, Function.update_self, hd_u, hj_u, hx_u, hy_u] using hU

/-! ### Oracle $U_\varphi$ (Repaired & Literal Fig. 5, Section 4.2, `main.tex:515-540`) -/

/-- Total scratch ancillas for `uPhiCircuit` and `uPhiFig5Circuit` (`rotAnc` + `fpmAnc`). -/
def uPhiAncSize (p w : ℕ) : ℕ := 2 ^ p * w + fpmAncSize p w

/-- **Repaired Oracle $U_\varphi$** (`arXiv:2309.01250`, Section 4.2, `main.tex:515-540`):
rotates `x` rightward by `j`, then applies leftward `ROT† |i⟩` to both `x` and `y`, runs `FPM`,
and uncomputes the rotations. Cleanly XORs `phiPred x y i j d` into `out` (for `d ≤ 2^p`). -/
noncomputable def uPhiCircuit {m p w : ℕ} (hw : 1 ≤ w)
    (iReg jReg : Fin p ↪ Fin m) (xStr yStr : Fin (2 ^ p * w) ↪ Fin m)
    (dReg : Fin (p + 1) ↪ Fin m) (out : Fin m)
    (anc : Fin (uPhiAncSize p w) ↪ Fin m)
    (hij : Disjoint (Finset.univ.image iReg) (Finset.univ.image jReg))
    (hix : Disjoint (Finset.univ.image iReg) (Finset.univ.image xStr))
    (hiy : Disjoint (Finset.univ.image iReg) (Finset.univ.image yStr))
    (hid : Disjoint (Finset.univ.image iReg) (Finset.univ.image dReg))
    (hio : out ∉ Finset.univ.image iReg)
    (hia : Disjoint (Finset.univ.image iReg) (Finset.univ.image anc))
    (hjx : Disjoint (Finset.univ.image jReg) (Finset.univ.image xStr))
    (hjy : Disjoint (Finset.univ.image jReg) (Finset.univ.image yStr))
    (hjd : Disjoint (Finset.univ.image jReg) (Finset.univ.image dReg))
    (hjo : out ∉ Finset.univ.image jReg)
    (hja : Disjoint (Finset.univ.image jReg) (Finset.univ.image anc))
    (hxy : Disjoint (Finset.univ.image xStr) (Finset.univ.image yStr))
    (hxd : Disjoint (Finset.univ.image xStr) (Finset.univ.image dReg))
    (hxo : out ∉ Finset.univ.image xStr)
    (hxa : Disjoint (Finset.univ.image xStr) (Finset.univ.image anc))
    (hyd : Disjoint (Finset.univ.image yStr) (Finset.univ.image dReg))
    (hyo : out ∉ Finset.univ.image yStr)
    (hya : Disjoint (Finset.univ.image yStr) (Finset.univ.image anc))
    (hdo : out ∉ Finset.univ.image dReg)
    (hda : Disjoint (Finset.univ.image dReg) (Finset.univ.image anc))
    (hao : out ∉ Finset.univ.image anc) : LayeredCircuit m :=
  let rotAnc : Fin (2 ^ p * w) ↪ Fin m := embSlice anc 0 (by dsimp only [uPhiAncSize]; omega)
  let fpmAnc : Fin (fpmAncSize p w) ↪ Fin m :=
    embSlice anc (2 ^ p * w) (by dsimp only [uPhiAncSize]; omega)
  let cRotJ := rotCircuit jReg xStr rotAnc hjx
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hja)
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hxa)
  let cRotIX := (rotCircuit iReg xStr rotAnc hix
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hia)
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hxa)).inv
  let cRotIY := (rotCircuit iReg yStr rotAnc hiy
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hia)
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hya)).inv
  let prep := LayeredCircuit.seq cRotJ (LayeredCircuit.seq cRotIX cRotIY)
  let cFpm := fpmCircuit hw xStr yStr dReg out fpmAnc hxy hxd hxo
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hxa) hyd hyo
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hya) hdo
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hda)
    (fun hm ↦ hao (image_embSlice_subset anc _ _ hm))
  let _ := hij; let _ := hid; let _ := hio; let _ := hjy; let _ := hjd; let _ := hjo
  LayeredCircuit.seq prep (LayeredCircuit.seq cFpm prep.inv)

/-- Depth bound of `uPhiCircuit`: `O(log² n + log n · log w)`. -/
theorem depth_uPhiCircuit_le {m p w : ℕ} (hw : 1 ≤ w)
    (iReg jReg : Fin p ↪ Fin m) (xStr yStr : Fin (2 ^ p * w) ↪ Fin m)
    (dReg : Fin (p + 1) ↪ Fin m) (out : Fin m)
    (anc : Fin (uPhiAncSize p w) ↪ Fin m)
    (hij : Disjoint (Finset.univ.image iReg) (Finset.univ.image jReg))
    (hix : Disjoint (Finset.univ.image iReg) (Finset.univ.image xStr))
    (hiy : Disjoint (Finset.univ.image iReg) (Finset.univ.image yStr))
    (hid : Disjoint (Finset.univ.image iReg) (Finset.univ.image dReg))
    (hio : out ∉ Finset.univ.image iReg)
    (hia : Disjoint (Finset.univ.image iReg) (Finset.univ.image anc))
    (hjx : Disjoint (Finset.univ.image jReg) (Finset.univ.image xStr))
    (hjy : Disjoint (Finset.univ.image jReg) (Finset.univ.image yStr))
    (hjd : Disjoint (Finset.univ.image jReg) (Finset.univ.image dReg))
    (hjo : out ∉ Finset.univ.image jReg)
    (hja : Disjoint (Finset.univ.image jReg) (Finset.univ.image anc))
    (hxy : Disjoint (Finset.univ.image xStr) (Finset.univ.image yStr))
    (hxd : Disjoint (Finset.univ.image xStr) (Finset.univ.image dReg))
    (hxo : out ∉ Finset.univ.image xStr)
    (hxa : Disjoint (Finset.univ.image xStr) (Finset.univ.image anc))
    (hyd : Disjoint (Finset.univ.image yStr) (Finset.univ.image dReg))
    (hyo : out ∉ Finset.univ.image yStr)
    (hya : Disjoint (Finset.univ.image yStr) (Finset.univ.image anc))
    (hdo : out ∉ Finset.univ.image dReg)
    (hda : Disjoint (Finset.univ.image dReg) (Finset.univ.image anc))
    (hao : out ∉ Finset.univ.image anc) :
    (uPhiCircuit hw iReg jReg xStr yStr dReg out anc hij hix hiy hid hio hia
      hjx hjy hjd hjo hja hxy hxd hxo hxa hyd hyo hya hdo hda hao).depth ≤
      12 * p ^ 2 + 12 * p * Nat.clog 2 w + 58 * p + 2 * Nat.clog 2 w + 23 := by
  simp only [uPhiCircuit, LayeredCircuit.depth_seq, LayeredCircuit.depth_inv]
  have h1 := depth_rotCircuit_poly_le hw jReg xStr
    (embSlice anc 0 (by dsimp only [uPhiAncSize]; omega)) hjx
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hja)
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hxa)
  have h2 := depth_rotCircuit_poly_le hw iReg xStr
    (embSlice anc 0 (by dsimp only [uPhiAncSize]; omega)) hix
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hia)
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hxa)
  have h3 := depth_rotCircuit_poly_le hw iReg yStr
    (embSlice anc 0 (by dsimp only [uPhiAncSize]; omega)) hiy
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hia)
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hya)
  have h4 := depth_fpmCircuit_le hw xStr yStr dReg out
    (embSlice anc (2 ^ p * w) (by dsimp only [uPhiAncSize]; omega)) hxy hxd hxo
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hxa) hyd hyo
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hya) hdo
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hda)
    (fun hm ↦ hao (image_embSlice_subset anc _ _ hm))
  linarith

/-- Exact computational-basis action of repaired `uPhiCircuit`: computes `phiPred x y i j d`. -/
theorem eval_uPhiCircuit_ket {m p w : ℕ} (hw : 1 ≤ w)
    (iReg jReg : Fin p ↪ Fin m) (xStr yStr : Fin (2 ^ p * w) ↪ Fin m)
    (dReg : Fin (p + 1) ↪ Fin m) (out : Fin m)
    (anc : Fin (uPhiAncSize p w) ↪ Fin m)
    (hij : Disjoint (Finset.univ.image iReg) (Finset.univ.image jReg))
    (hix : Disjoint (Finset.univ.image iReg) (Finset.univ.image xStr))
    (hiy : Disjoint (Finset.univ.image iReg) (Finset.univ.image yStr))
    (hid : Disjoint (Finset.univ.image iReg) (Finset.univ.image dReg))
    (hio : out ∉ Finset.univ.image iReg)
    (hia : Disjoint (Finset.univ.image iReg) (Finset.univ.image anc))
    (hjx : Disjoint (Finset.univ.image jReg) (Finset.univ.image xStr))
    (hjy : Disjoint (Finset.univ.image jReg) (Finset.univ.image yStr))
    (hjd : Disjoint (Finset.univ.image jReg) (Finset.univ.image dReg))
    (hjo : out ∉ Finset.univ.image jReg)
    (hja : Disjoint (Finset.univ.image jReg) (Finset.univ.image anc))
    (hxy : Disjoint (Finset.univ.image xStr) (Finset.univ.image yStr))
    (hxd : Disjoint (Finset.univ.image xStr) (Finset.univ.image dReg))
    (hxo : out ∉ Finset.univ.image xStr)
    (hxa : Disjoint (Finset.univ.image xStr) (Finset.univ.image anc))
    (hyd : Disjoint (Finset.univ.image yStr) (Finset.univ.image dReg))
    (hyo : out ∉ Finset.univ.image yStr)
    (hya : Disjoint (Finset.univ.image yStr) (Finset.univ.image anc))
    (hdo : out ∉ Finset.univ.image dReg)
    (hda : Disjoint (Finset.univ.image dReg) (Finset.univ.image anc))
    (hao : out ∉ Finset.univ.image anc)
    (x : Fin m → Bool) (hclean : ∀ i : Fin (uPhiAncSize p w), x (anc i) = false)
    (hd : decodeBits (x ∘ dReg) ≤ 2 ^ p) :
    (uPhiCircuit hw iReg jReg xStr yStr dReg out anc hij hix hiy hid hio hia
      hjx hjy hjd hjo hja hxy hxd hxo hxa hyd hyo hya hdo hda hao).eval (ket x) =
      ket (Function.update x out (x out ^^
        phiPred (readStr x xStr) (readStr x yStr) (decodeBits (x ∘ iReg))
          (decodeBits (x ∘ jReg)) (decodeBits (x ∘ dReg)))) := by
  let rotAnc : Fin (2 ^ p * w) ↪ Fin m := embSlice anc 0 (by dsimp only [uPhiAncSize]; omega)
  let fpmAnc : Fin (fpmAncSize p w) ↪ Fin m :=
    embSlice anc (2 ^ p * w) (by dsimp only [uPhiAncSize]; omega)
  let cRotJ := rotCircuit jReg xStr rotAnc hjx
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hja)
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hxa)
  let cRotIX := (rotCircuit iReg xStr rotAnc hix
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hia)
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hxa)).inv
  let cRotIY := (rotCircuit iReg yStr rotAnc hiy
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hia)
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hya)).inv
  let prep := LayeredCircuit.seq cRotJ (LayeredCircuit.seq cRotIX cRotIY)
  obtain ⟨y1, hy1_eval, hy1_off, hy1_rot⟩ := eval_rotCircuit_ket jReg xStr rotAnc hjx
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hja)
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hxa)
    x (fun i ↦ by rw [embSlice_apply]; exact hclean _)
  have hy1_anc : ∀ i : Fin (uPhiAncSize p w), y1 (anc i) = false := fun i ↦ by
    rw [hy1_off _ fun hm ↦ Finset.disjoint_left.mp hxa hm
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)), hclean i]
  have hy1_i : y1 ∘ iReg = x ∘ iReg := funext fun i ↦
    hy1_off _ fun hm ↦ Finset.disjoint_left.mp hix
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hm
  obtain ⟨y2, hy2_eval, hy2_off, hy2_rot⟩ := eval_rotCircuit_inv_ket iReg xStr rotAnc hix
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hia)
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hxa)
    y1 (fun i ↦ by rw [embSlice_apply]; exact hy1_anc _)
  have hy2_anc : ∀ i : Fin (uPhiAncSize p w), y2 (anc i) = false := fun i ↦ by
    rw [hy2_off _ fun hm ↦ Finset.disjoint_left.mp hxa hm
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)), hy1_anc i]
  have hy2_i : y2 ∘ iReg = x ∘ iReg := funext fun i ↦ by
    rw [Function.comp_apply, hy2_off _ fun hm ↦ Finset.disjoint_left.mp hix
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hm]
    exact congrFun hy1_i i
  have hy2_y : readStr y2 yStr = readStr x yStr := readStr_eq_of_eq_on fun j hj ↦ by
    rw [hy2_off j fun hm ↦ Finset.disjoint_left.mp hxy hm hj,
      hy1_off j fun hm ↦ Finset.disjoint_left.mp hxy hm hj]
  obtain ⟨y3, hy3_eval, hy3_off, hy3_rot⟩ := eval_rotCircuit_inv_ket iReg yStr rotAnc hiy
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hia)
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hya)
    y2 (fun i ↦ by rw [embSlice_apply]; exact hy2_anc _)
  have hprep_eval : prep.eval (ket x) = ket y3 := by
    simp only [prep, cRotJ, cRotIX, cRotIY, LayeredCircuit.eval_seq]
    rw [hy1_eval, hy2_eval, hy3_eval]
  have hy3_x : readStr y3 xStr =
      rotLeft (rotRight (readStr x xStr) (decodeBits (x ∘ jReg))) (decodeBits (x ∘ iReg)) := by
    rw [readStr_eq_of_eq_on (fun j hj ↦ hy3_off j fun hm ↦ Finset.disjoint_left.mp hxy hj hm),
      hy2_rot, hy1_rot, hy1_i]
  have hy3_y : readStr y3 yStr = rotLeft (readStr x yStr) (decodeBits (x ∘ iReg)) := by
    rw [hy3_rot, hy2_y, hy2_i]
  have hy3_d : y3 ∘ dReg = x ∘ dReg := funext fun i ↦ by
    rw [Function.comp_apply,
      hy3_off _ fun hm ↦ Finset.disjoint_left.mp hyd hm
        (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
      hy2_off _ fun hm ↦ Finset.disjoint_left.mp hxd hm
        (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
      hy1_off _ fun hm ↦ Finset.disjoint_left.mp hxd hm
        (Finset.mem_image_of_mem _ (Finset.mem_univ i))]
    rfl
  have hy3_fpm : ∀ i : Fin (fpmAncSize p w), y3 (fpmAnc i) = false := fun i ↦ by
    rw [hy3_off _ fun hm ↦ Finset.disjoint_left.mp hya hm
      (image_embSlice_subset anc _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
      embSlice_apply, hy2_anc _]
  have hout_not : out ∉ prep.wireSet := by
    intro hm
    simp only [prep, cRotJ, cRotIX, cRotIY, LayeredCircuit.wireSet_seq, LayeredCircuit.wireSet_inv,
      Finset.mem_union] at hm
    rcases hm with h1 | (h2 | h3)
    · have hs := wireSet_rotCircuit_subset jReg xStr rotAnc hjx
        (Disjoint.mono_right (image_embSlice_subset anc _ _) hja)
        (Disjoint.mono_right (image_embSlice_subset anc _ _) hxa) h1
      simp only [Finset.mem_union] at hs
      rcases hs with (h | h) | h
      · exact hjo h
      · exact hxo h
      · exact hao (image_embSlice_subset anc _ _ h)
    · have hs := wireSet_rotCircuit_subset iReg xStr rotAnc hix
        (Disjoint.mono_right (image_embSlice_subset anc _ _) hia)
        (Disjoint.mono_right (image_embSlice_subset anc _ _) hxa) h2
      simp only [Finset.mem_union] at hs
      rcases hs with (h | h) | h
      · exact hio h
      · exact hxo h
      · exact hao (image_embSlice_subset anc _ _ h)
    · have hs := wireSet_rotCircuit_subset iReg yStr rotAnc hiy
        (Disjoint.mono_right (image_embSlice_subset anc _ _) hia)
        (Disjoint.mono_right (image_embSlice_subset anc _ _) hya) h3
      simp only [Finset.mem_union] at hs
      rcases hs with (h | h) | h
      · exact hio h
      · exact hyo h
      · exact hao (image_embSlice_subset anc _ _ h)
  have hFpm := eval_fpmCircuit_ket hw xStr yStr dReg out fpmAnc hxy hxd hxo
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hxa) hyd hyo
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hya) hdo
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hda)
    (fun hm ↦ hao (image_embSlice_subset anc _ _ hm)) y3 hy3_fpm (by rwa [hy3_d])
  rw [hy3_x, hy3_y, hy3_d, phiPred_eq_fpm_rotLeft _ _ _ _ hd] at hFpm
  have ⟨hupd, hy3o⟩ := eval_ket_update_of_notMem_wireSet hout_not hprep_eval
    (x out ^^ phiPred (readStr x xStr) (readStr x yStr) (decodeBits (x ∘ iReg))
      (decodeBits (x ∘ jReg)) (decodeBits (x ∘ dReg)))
  dsimp only [uPhiCircuit]
  simp only [LayeredCircuit.eval_seq]
  rw [hy1_eval, hy2_eval, hy3_eval, hFpm, hy3o, ← hupd, LayeredCircuit.eval_inv_eval]

/-- Phase-kickback oracle $P_\varphi$ (`depth = uPhiCircuit.depth + 4`). -/
noncomputable def pPhiCircuit {m p w : ℕ} (hw : 1 ≤ w)
    (iReg jReg : Fin p ↪ Fin m) (xStr yStr : Fin (2 ^ p * w) ↪ Fin m)
    (dReg : Fin (p + 1) ↪ Fin m) (out : Fin m)
    (anc : Fin (uPhiAncSize p w) ↪ Fin m)
    (hij : Disjoint (Finset.univ.image iReg) (Finset.univ.image jReg))
    (hix : Disjoint (Finset.univ.image iReg) (Finset.univ.image xStr))
    (hiy : Disjoint (Finset.univ.image iReg) (Finset.univ.image yStr))
    (hid : Disjoint (Finset.univ.image iReg) (Finset.univ.image dReg))
    (hio : out ∉ Finset.univ.image iReg)
    (hia : Disjoint (Finset.univ.image iReg) (Finset.univ.image anc))
    (hjx : Disjoint (Finset.univ.image jReg) (Finset.univ.image xStr))
    (hjy : Disjoint (Finset.univ.image jReg) (Finset.univ.image yStr))
    (hjd : Disjoint (Finset.univ.image jReg) (Finset.univ.image dReg))
    (hjo : out ∉ Finset.univ.image jReg)
    (hja : Disjoint (Finset.univ.image jReg) (Finset.univ.image anc))
    (hxy : Disjoint (Finset.univ.image xStr) (Finset.univ.image yStr))
    (hxd : Disjoint (Finset.univ.image xStr) (Finset.univ.image dReg))
    (hxo : out ∉ Finset.univ.image xStr)
    (hxa : Disjoint (Finset.univ.image xStr) (Finset.univ.image anc))
    (hyd : Disjoint (Finset.univ.image yStr) (Finset.univ.image dReg))
    (hyo : out ∉ Finset.univ.image yStr)
    (hya : Disjoint (Finset.univ.image yStr) (Finset.univ.image anc))
    (hdo : out ∉ Finset.univ.image dReg)
    (hda : Disjoint (Finset.univ.image dReg) (Finset.univ.image anc))
    (hao : out ∉ Finset.univ.image anc) : LayeredCircuit m :=
  phaseKickback (uPhiCircuit hw iReg jReg xStr yStr dReg out anc hij hix hiy hid hio hia
    hjx hjy hjd hjo hja hxy hxd hxo hxa hyd hyo hya hdo hda hao) out

theorem depth_pPhiCircuit_le {m p w : ℕ} (hw : 1 ≤ w)
    (iReg jReg : Fin p ↪ Fin m) (xStr yStr : Fin (2 ^ p * w) ↪ Fin m)
    (dReg : Fin (p + 1) ↪ Fin m) (out : Fin m)
    (anc : Fin (uPhiAncSize p w) ↪ Fin m)
    (hij : Disjoint (Finset.univ.image iReg) (Finset.univ.image jReg))
    (hix : Disjoint (Finset.univ.image iReg) (Finset.univ.image xStr))
    (hiy : Disjoint (Finset.univ.image iReg) (Finset.univ.image yStr))
    (hid : Disjoint (Finset.univ.image iReg) (Finset.univ.image dReg))
    (hio : out ∉ Finset.univ.image iReg)
    (hia : Disjoint (Finset.univ.image iReg) (Finset.univ.image anc))
    (hjx : Disjoint (Finset.univ.image jReg) (Finset.univ.image xStr))
    (hjy : Disjoint (Finset.univ.image jReg) (Finset.univ.image yStr))
    (hjd : Disjoint (Finset.univ.image jReg) (Finset.univ.image dReg))
    (hjo : out ∉ Finset.univ.image jReg)
    (hja : Disjoint (Finset.univ.image jReg) (Finset.univ.image anc))
    (hxy : Disjoint (Finset.univ.image xStr) (Finset.univ.image yStr))
    (hxd : Disjoint (Finset.univ.image xStr) (Finset.univ.image dReg))
    (hxo : out ∉ Finset.univ.image xStr)
    (hxa : Disjoint (Finset.univ.image xStr) (Finset.univ.image anc))
    (hyd : Disjoint (Finset.univ.image yStr) (Finset.univ.image dReg))
    (hyo : out ∉ Finset.univ.image yStr)
    (hya : Disjoint (Finset.univ.image yStr) (Finset.univ.image anc))
    (hdo : out ∉ Finset.univ.image dReg)
    (hda : Disjoint (Finset.univ.image dReg) (Finset.univ.image anc))
    (hao : out ∉ Finset.univ.image anc) :
    (pPhiCircuit hw iReg jReg xStr yStr dReg out anc hij hix hiy hid hio hia
      hjx hjy hjd hjo hja hxy hxd hxo hxa hyd hyo hya hdo hda hao).depth ≤
      12 * p ^ 2 + 12 * p * Nat.clog 2 w + 58 * p + 2 * Nat.clog 2 w + 27 := by
  simp only [pPhiCircuit, depth_phaseKickback]
  have h := depth_uPhiCircuit_le hw iReg jReg xStr yStr dReg out anc hij hix hiy hid hio hia
    hjx hjy hjd hjo hja hxy hxd hxo hxa hyd hyo hya hdo hda hao
  omega

theorem eval_pPhiCircuit_ket {m p w : ℕ} (hw : 1 ≤ w)
    (iReg jReg : Fin p ↪ Fin m) (xStr yStr : Fin (2 ^ p * w) ↪ Fin m)
    (dReg : Fin (p + 1) ↪ Fin m) (out : Fin m)
    (anc : Fin (uPhiAncSize p w) ↪ Fin m)
    (hij : Disjoint (Finset.univ.image iReg) (Finset.univ.image jReg))
    (hix : Disjoint (Finset.univ.image iReg) (Finset.univ.image xStr))
    (hiy : Disjoint (Finset.univ.image iReg) (Finset.univ.image yStr))
    (hid : Disjoint (Finset.univ.image iReg) (Finset.univ.image dReg))
    (hio : out ∉ Finset.univ.image iReg)
    (hia : Disjoint (Finset.univ.image iReg) (Finset.univ.image anc))
    (hjx : Disjoint (Finset.univ.image jReg) (Finset.univ.image xStr))
    (hjy : Disjoint (Finset.univ.image jReg) (Finset.univ.image yStr))
    (hjd : Disjoint (Finset.univ.image jReg) (Finset.univ.image dReg))
    (hjo : out ∉ Finset.univ.image jReg)
    (hja : Disjoint (Finset.univ.image jReg) (Finset.univ.image anc))
    (hxy : Disjoint (Finset.univ.image xStr) (Finset.univ.image yStr))
    (hxd : Disjoint (Finset.univ.image xStr) (Finset.univ.image dReg))
    (hxo : out ∉ Finset.univ.image xStr)
    (hxa : Disjoint (Finset.univ.image xStr) (Finset.univ.image anc))
    (hyd : Disjoint (Finset.univ.image yStr) (Finset.univ.image dReg))
    (hyo : out ∉ Finset.univ.image yStr)
    (hya : Disjoint (Finset.univ.image yStr) (Finset.univ.image anc))
    (hdo : out ∉ Finset.univ.image dReg)
    (hda : Disjoint (Finset.univ.image dReg) (Finset.univ.image anc))
    (hao : out ∉ Finset.univ.image anc)
    (x : Fin m → Bool) (hx0 : x out = false)
    (hclean : ∀ i : Fin (uPhiAncSize p w), x (anc i) = false)
    (hd : decodeBits (x ∘ dReg) ≤ 2 ^ p) :
    (pPhiCircuit hw iReg jReg xStr yStr dReg out anc hij hix hiy hid hio hia
      hjx hjy hjd hjo hja hxy hxd hxo hxa hyd hyo hya hdo hda hao).eval (ket x) =
      (if phiPred (readStr x xStr) (readStr x yStr) (decodeBits (x ∘ iReg))
            (decodeBits (x ∘ jReg)) (decodeBits (x ∘ dReg))
        then (-1 : ℂ) else 1) • ket x := by
  refine eval_phaseKickback_ket _ out hx0 fun c ↦ ?_
  have hcl : ∀ i : Fin (uPhiAncSize p w), Function.update x out c (anc i) = false := fun i ↦ by
    rw [Function.update_of_ne (ne_of_notMem_image hao i), hclean i]
  have hd_u : Function.update x out c ∘ dReg = x ∘ dReg := funext fun i ↦ by
    rw [Function.comp_apply, Function.update_of_ne (ne_of_notMem_image hdo i)]; rfl
  have hi_u : Function.update x out c ∘ iReg = x ∘ iReg := funext fun i ↦ by
    rw [Function.comp_apply, Function.update_of_ne (ne_of_notMem_image hio i)]; rfl
  have hj_u : Function.update x out c ∘ jReg = x ∘ jReg := funext fun i ↦ by
    rw [Function.comp_apply, Function.update_of_ne (ne_of_notMem_image hjo i)]; rfl
  have hx_u : readStr (Function.update x out c) xStr = readStr x xStr := readStr_eq_of_eq_on
    fun j hj ↦ Function.update_of_ne (fun h : j = out ↦ hxo (h ▸ hj)) _ _
  have hy_u : readStr (Function.update x out c) yStr = readStr x yStr := readStr_eq_of_eq_on
    fun j hj ↦ Function.update_of_ne (fun h : j = out ↦ hyo (h ▸ hj)) _ _
  have hU := eval_uPhiCircuit_ket hw iReg jReg xStr yStr dReg out anc hij hix hiy hid hio hia
    hjx hjy hjd hjo hja hxy hxd hxo hxa hyd hyo hya hdo hda hao
    (Function.update x out c) hcl (by rwa [hd_u])
  simpa [Function.update_idem, Function.update_self, hd_u, hi_u, hj_u, hx_u, hy_u] using hU

/-- **Literal Fig. 5 circuit for $U_\varphi$** (`arXiv:2309.01250`, Section 4.2, `main.tex:520-540`,
Discrepancy #3): applies rightward `ROT |i⟩` (instead of leftward `ROT† |i⟩`) to both `x` and `y`
before `FPM`, which computes `phiPred x y ((2^p - i % 2^p) % 2^p) j d` rather than
`phiPred x y i j d`. -/
noncomputable def uPhiFig5Circuit {m p w : ℕ} (hw : 1 ≤ w)
    (iReg jReg : Fin p ↪ Fin m) (xStr yStr : Fin (2 ^ p * w) ↪ Fin m)
    (dReg : Fin (p + 1) ↪ Fin m) (out : Fin m)
    (anc : Fin (uPhiAncSize p w) ↪ Fin m)
    (hij : Disjoint (Finset.univ.image iReg) (Finset.univ.image jReg))
    (hix : Disjoint (Finset.univ.image iReg) (Finset.univ.image xStr))
    (hiy : Disjoint (Finset.univ.image iReg) (Finset.univ.image yStr))
    (hid : Disjoint (Finset.univ.image iReg) (Finset.univ.image dReg))
    (hio : out ∉ Finset.univ.image iReg)
    (hia : Disjoint (Finset.univ.image iReg) (Finset.univ.image anc))
    (hjx : Disjoint (Finset.univ.image jReg) (Finset.univ.image xStr))
    (hjy : Disjoint (Finset.univ.image jReg) (Finset.univ.image yStr))
    (hjd : Disjoint (Finset.univ.image jReg) (Finset.univ.image dReg))
    (hjo : out ∉ Finset.univ.image jReg)
    (hja : Disjoint (Finset.univ.image jReg) (Finset.univ.image anc))
    (hxy : Disjoint (Finset.univ.image xStr) (Finset.univ.image yStr))
    (hxd : Disjoint (Finset.univ.image xStr) (Finset.univ.image dReg))
    (hxo : out ∉ Finset.univ.image xStr)
    (hxa : Disjoint (Finset.univ.image xStr) (Finset.univ.image anc))
    (hyd : Disjoint (Finset.univ.image yStr) (Finset.univ.image dReg))
    (hyo : out ∉ Finset.univ.image yStr)
    (hya : Disjoint (Finset.univ.image yStr) (Finset.univ.image anc))
    (hdo : out ∉ Finset.univ.image dReg)
    (hda : Disjoint (Finset.univ.image dReg) (Finset.univ.image anc))
    (hao : out ∉ Finset.univ.image anc) : LayeredCircuit m :=
  let rotAnc : Fin (2 ^ p * w) ↪ Fin m := embSlice anc 0 (by dsimp only [uPhiAncSize]; omega)
  let fpmAnc : Fin (fpmAncSize p w) ↪ Fin m :=
    embSlice anc (2 ^ p * w) (by dsimp only [uPhiAncSize]; omega)
  let cRotJ := rotCircuit jReg xStr rotAnc hjx
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hja)
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hxa)
  let cRotIX := rotCircuit iReg xStr rotAnc hix
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hia)
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hxa)
  let cRotIY := rotCircuit iReg yStr rotAnc hiy
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hia)
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hya)
  let prep := LayeredCircuit.seq cRotJ (LayeredCircuit.seq cRotIX cRotIY)
  let cFpm := fpmCircuit hw xStr yStr dReg out fpmAnc hxy hxd hxo
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hxa) hyd hyo
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hya) hdo
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hda)
    (fun hm ↦ hao (image_embSlice_subset anc _ _ hm))
  let _ := hij; let _ := hid; let _ := hio; let _ := hjy; let _ := hjd; let _ := hjo
  LayeredCircuit.seq prep (LayeredCircuit.seq cFpm prep.inv)

/-- Exact computational-basis action of literal Fig. 5 `uPhiFig5Circuit` (`main.tex:520-540`),
demonstrating Discrepancy #3 directly at the elementary-gate level: it evaluates
`phiPred x y ((2^p - i % 2^p) % 2^p) j d` rather than `phiPred x y i j d`. -/
theorem eval_uPhiFig5Circuit_ket {m p w : ℕ} (hw : 1 ≤ w)
    (iReg jReg : Fin p ↪ Fin m) (xStr yStr : Fin (2 ^ p * w) ↪ Fin m)
    (dReg : Fin (p + 1) ↪ Fin m) (out : Fin m)
    (anc : Fin (uPhiAncSize p w) ↪ Fin m)
    (hij : Disjoint (Finset.univ.image iReg) (Finset.univ.image jReg))
    (hix : Disjoint (Finset.univ.image iReg) (Finset.univ.image xStr))
    (hiy : Disjoint (Finset.univ.image iReg) (Finset.univ.image yStr))
    (hid : Disjoint (Finset.univ.image iReg) (Finset.univ.image dReg))
    (hio : out ∉ Finset.univ.image iReg)
    (hia : Disjoint (Finset.univ.image iReg) (Finset.univ.image anc))
    (hjx : Disjoint (Finset.univ.image jReg) (Finset.univ.image xStr))
    (hjy : Disjoint (Finset.univ.image jReg) (Finset.univ.image yStr))
    (hjd : Disjoint (Finset.univ.image jReg) (Finset.univ.image dReg))
    (hjo : out ∉ Finset.univ.image jReg)
    (hja : Disjoint (Finset.univ.image jReg) (Finset.univ.image anc))
    (hxy : Disjoint (Finset.univ.image xStr) (Finset.univ.image yStr))
    (hxd : Disjoint (Finset.univ.image xStr) (Finset.univ.image dReg))
    (hxo : out ∉ Finset.univ.image xStr)
    (hxa : Disjoint (Finset.univ.image xStr) (Finset.univ.image anc))
    (hyd : Disjoint (Finset.univ.image yStr) (Finset.univ.image dReg))
    (hyo : out ∉ Finset.univ.image yStr)
    (hya : Disjoint (Finset.univ.image yStr) (Finset.univ.image anc))
    (hdo : out ∉ Finset.univ.image dReg)
    (hda : Disjoint (Finset.univ.image dReg) (Finset.univ.image anc))
    (hao : out ∉ Finset.univ.image anc)
    (x : Fin m → Bool) (hclean : ∀ i : Fin (uPhiAncSize p w), x (anc i) = false)
    (hd : decodeBits (x ∘ dReg) ≤ 2 ^ p) :
    (uPhiFig5Circuit hw iReg jReg xStr yStr dReg out anc hij hix hiy hid hio hia
      hjx hjy hjd hjo hja hxy hxd hxo hxa hyd hyo hya hdo hda hao).eval (ket x) =
      ket (Function.update x out (x out ^^
        phiPred (readStr x xStr) (readStr x yStr)
          ((2 ^ p - decodeBits (x ∘ iReg) % 2 ^ p) % 2 ^ p)
          (decodeBits (x ∘ jReg)) (decodeBits (x ∘ dReg)))) := by
  let rotAnc : Fin (2 ^ p * w) ↪ Fin m := embSlice anc 0 (by dsimp only [uPhiAncSize]; omega)
  let fpmAnc : Fin (fpmAncSize p w) ↪ Fin m :=
    embSlice anc (2 ^ p * w) (by dsimp only [uPhiAncSize]; omega)
  let cRotJ := rotCircuit jReg xStr rotAnc hjx
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hja)
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hxa)
  let cRotIX := rotCircuit iReg xStr rotAnc hix
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hia)
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hxa)
  let cRotIY := rotCircuit iReg yStr rotAnc hiy
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hia)
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hya)
  let prep := LayeredCircuit.seq cRotJ (LayeredCircuit.seq cRotIX cRotIY)
  obtain ⟨y1, hy1_eval, hy1_off, hy1_rot⟩ := eval_rotCircuit_ket jReg xStr rotAnc hjx
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hja)
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hxa)
    x (fun i ↦ by rw [embSlice_apply]; exact hclean _)
  have hy1_anc : ∀ i : Fin (uPhiAncSize p w), y1 (anc i) = false := fun i ↦ by
    rw [hy1_off _ fun hm ↦ Finset.disjoint_left.mp hxa hm
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)), hclean i]
  have hy1_i : y1 ∘ iReg = x ∘ iReg := funext fun i ↦
    hy1_off _ fun hm ↦ Finset.disjoint_left.mp hix
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hm
  obtain ⟨y2, hy2_eval, hy2_off, hy2_rot⟩ := eval_rotCircuit_ket iReg xStr rotAnc hix
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hia)
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hxa)
    y1 (fun i ↦ by rw [embSlice_apply]; exact hy1_anc _)
  have hy2_anc : ∀ i : Fin (uPhiAncSize p w), y2 (anc i) = false := fun i ↦ by
    rw [hy2_off _ fun hm ↦ Finset.disjoint_left.mp hxa hm
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)), hy1_anc i]
  have hy2_i : y2 ∘ iReg = x ∘ iReg := funext fun i ↦ by
    rw [Function.comp_apply, hy2_off _ fun hm ↦ Finset.disjoint_left.mp hix
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hm]
    exact congrFun hy1_i i
  have hy2_y : readStr y2 yStr = readStr x yStr := readStr_eq_of_eq_on fun j hj ↦ by
    rw [hy2_off j fun hm ↦ Finset.disjoint_left.mp hxy hm hj,
      hy1_off j fun hm ↦ Finset.disjoint_left.mp hxy hm hj]
  obtain ⟨y3, hy3_eval, hy3_off, hy3_rot⟩ := eval_rotCircuit_ket iReg yStr rotAnc hiy
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hia)
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hya)
    y2 (fun i ↦ by rw [embSlice_apply]; exact hy2_anc _)
  have hprep_eval : prep.eval (ket x) = ket y3 := by
    simp only [prep, cRotJ, cRotIX, cRotIY, LayeredCircuit.eval_seq]
    rw [hy1_eval, hy2_eval, hy3_eval]
  have hy3_x : readStr y3 xStr =
      rotRight (readStr x xStr) (decodeBits (x ∘ jReg) + decodeBits (x ∘ iReg)) := by
    rw [readStr_eq_of_eq_on (fun j hj ↦ hy3_off j fun hm ↦ Finset.disjoint_left.mp hxy hj hm),
      hy2_rot, hy1_rot, hy1_i, rotRight_rotRight]
  have hy3_y : readStr y3 yStr = rotRight (readStr x yStr) (decodeBits (x ∘ iReg)) := by
    rw [hy3_rot, hy2_y, hy2_i]
  have hy3_d : y3 ∘ dReg = x ∘ dReg := funext fun i ↦ by
    rw [Function.comp_apply,
      hy3_off _ fun hm ↦ Finset.disjoint_left.mp hyd hm
        (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
      hy2_off _ fun hm ↦ Finset.disjoint_left.mp hxd hm
        (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
      hy1_off _ fun hm ↦ Finset.disjoint_left.mp hxd hm
        (Finset.mem_image_of_mem _ (Finset.mem_univ i))]
    rfl
  have hy3_fpm : ∀ i : Fin (fpmAncSize p w), y3 (fpmAnc i) = false := fun i ↦ by
    rw [hy3_off _ fun hm ↦ Finset.disjoint_left.mp hya hm
      (image_embSlice_subset anc _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
      embSlice_apply, hy2_anc _]
  have hout_not : out ∉ prep.wireSet := by
    intro hm
    simp only [prep, cRotJ, cRotIX, cRotIY, LayeredCircuit.wireSet_seq, Finset.mem_union] at hm
    rcases hm with h1 | (h2 | h3)
    · have hs := wireSet_rotCircuit_subset jReg xStr rotAnc hjx
        (Disjoint.mono_right (image_embSlice_subset anc _ _) hja)
        (Disjoint.mono_right (image_embSlice_subset anc _ _) hxa) h1
      simp only [Finset.mem_union] at hs
      rcases hs with (h | h) | h
      · exact hjo h
      · exact hxo h
      · exact hao (image_embSlice_subset anc _ _ h)
    · have hs := wireSet_rotCircuit_subset iReg xStr rotAnc hix
        (Disjoint.mono_right (image_embSlice_subset anc _ _) hia)
        (Disjoint.mono_right (image_embSlice_subset anc _ _) hxa) h2
      simp only [Finset.mem_union] at hs
      rcases hs with (h | h) | h
      · exact hio h
      · exact hxo h
      · exact hao (image_embSlice_subset anc _ _ h)
    · have hs := wireSet_rotCircuit_subset iReg yStr rotAnc hiy
        (Disjoint.mono_right (image_embSlice_subset anc _ _) hia)
        (Disjoint.mono_right (image_embSlice_subset anc _ _) hya) h3
      simp only [Finset.mem_union] at hs
      rcases hs with (h | h) | h
      · exact hio h
      · exact hyo h
      · exact hao (image_embSlice_subset anc _ _ h)
  have hFpm := eval_fpmCircuit_ket hw xStr yStr dReg out fpmAnc hxy hxd hxo
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hxa) hyd hyo
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hya) hdo
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hda)
    (fun hm ↦ hao (image_embSlice_subset anc _ _ hm)) y3 hy3_fpm (by rwa [hy3_d])
  rw [hy3_x, hy3_y, hy3_d, fig5_phi_formula_eq_neg_index _ _ _ _ hd] at hFpm
  have ⟨hupd, hy3o⟩ := eval_ket_update_of_notMem_wireSet hout_not hprep_eval
    (x out ^^ phiPred (readStr x xStr) (readStr x yStr)
      ((2 ^ p - decodeBits (x ∘ iReg) % 2 ^ p) % 2 ^ p)
      (decodeBits (x ∘ jReg)) (decodeBits (x ∘ dReg)))
  dsimp only [uPhiFig5Circuit]
  simp only [LayeredCircuit.eval_seq]
  rw [hy1_eval, hy2_eval, hy3_eval, hFpm, hy3o, ← hupd, LayeredCircuit.eval_inv_eval]

/-! ### Depth-1 Character-Reversing Copy (`revCopyCircuit`) and Oracle $U_\rho$ (Section 5) -/

/-- Depth-1 character-reversing CNOT fanout: copies `readStr x src` in reverse character order
into clean `dst` (leaving `src` and external wires unchanged). -/
private noncomputable def revCopyCircuit {m p w : ℕ} (hw : 1 ≤ w)
    (src dst : Fin (2 ^ p * w) ↪ Fin m)
    (hdisj : Disjoint (Finset.univ.image src) (Finset.univ.image dst)) : LayeredCircuit m :=
  let revIdx : Fin (2 ^ p * w) → Fin (2 ^ p * w) := fun t ↦
    let k := t.val / w
    let c := t.val % w
    have hk : k < 2 ^ p := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using t.isLt)
    have hc : c < w := Nat.mod_lt _ hw
    have hp1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    ⟨(2 ^ p - 1 - k) * w + c, by
      have h1 : 2 ^ p - 1 - k < 2 ^ p :=
        Nat.lt_of_le_of_lt (Nat.sub_le ..) (Nat.sub_lt hp1 Nat.zero_lt_one)
      have h2 : (2 ^ p - 1 - k) * w + w ≤ 2 ^ p * w := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right w (by omega)
      omega⟩
  have hrev_inj : Function.Injective revIdx := fun a b hab ↦ by
    have hval : (2 ^ p - 1 - a.val / w) * w + a.val % w =
        (2 ^ p - 1 - b.val / w) * w + b.val % w := Fin.mk.inj hab
    have hmod := congrArg (· % w) hval
    have hdiv := congrArg (· / w) hval
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt (Nat.mod_lt a.val hw), Nat.mod_eq_of_lt (Nat.mod_lt b.val hw)] at hmod
    rw [Nat.add_comm _ (a.val % w), Nat.add_comm _ (b.val % w),
      Nat.add_mul_div_right _ _ hw, Nat.add_mul_div_right _ _ hw,
      Nat.div_eq_of_lt (Nat.mod_lt a.val hw), Nat.div_eq_of_lt (Nat.mod_lt b.val hw),
      zero_add, zero_add] at hdiv
    have hka : a.val / w < 2 ^ p := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using a.isLt)
    have hkb : b.val / w < 2 ^ p := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using b.isLt)
    have hk_eq : a.val / w = b.val / w := by omega
    exact Fin.ext (by rw [← Nat.div_add_mod a.val w, ← Nat.div_add_mod b.val w, hk_eq, hmod])
  let cs : Fin (2 ^ p * w) → LayeredCircuit m := fun t ↦
    cnotGate (src (revIdx t)) (dst t) (ne_of_disjoint_image hdisj _ _)
  have hpw : (List.ofFn cs).Pairwise (fun c₁ c₂ ↦ Disjoint c₁.wireSet c₂.wireSet) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn, cs, wireSet_cnotGate]
    have hne : (⟨i, by simpa using hi⟩ : Fin (2 ^ p * w)) ≠ ⟨j, by simpa using hj⟩ :=
      fun h ↦ by have := Fin.mk.inj h; omega
    refine Finset.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
    rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
    · exact hne (hrev_inj (src.injective h))
    · exact ne_of_disjoint_image hdisj _ _ h
    · exact ne_of_disjoint_image hdisj _ _ h.symm
    · exact hne (dst.injective h)
  LayeredCircuit.parList (List.ofFn cs) hpw

private theorem depth_revCopyCircuit_le {m p w : ℕ} (hw : 1 ≤ w)
    (src dst : Fin (2 ^ p * w) ↪ Fin m)
    (hdisj : Disjoint (Finset.univ.image src) (Finset.univ.image dst)) :
    (revCopyCircuit hw src dst hdisj).depth ≤ 1 :=
  LayeredCircuit.depth_parList_le _ _ (d := 1) fun C hC ↦ by
    rcases List.mem_ofFn.mp hC with ⟨t, rfl⟩; simp [depth_cnotGate]

private theorem wireSet_revCopyCircuit_subset {m p w : ℕ} (hw : 1 ≤ w)
    (src dst : Fin (2 ^ p * w) ↪ Fin m)
    (hdisj : Disjoint (Finset.univ.image src) (Finset.univ.image dst)) :
    (revCopyCircuit hw src dst hdisj).wireSet ⊆ Finset.univ.image src ∪ Finset.univ.image dst := by
  intro j hj
  simp only [revCopyCircuit, LayeredCircuit.mem_wireSet_parList] at hj
  rcases hj with ⟨C, hC, hjC⟩
  rcases List.mem_ofFn.mp hC with ⟨t, rfl⟩
  rw [wireSet_cnotGate] at hjC
  simp only [Finset.mem_insert, Finset.mem_singleton] at hjC
  rcases hjC with rfl | rfl
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))

private theorem eval_revCopyCircuit_ket {m p w : ℕ} (hw : 1 ≤ w)
    (src dst : Fin (2 ^ p * w) ↪ Fin m)
    (hdisj : Disjoint (Finset.univ.image src) (Finset.univ.image dst))
    (x : Fin m → Bool) (hclean : ∀ i : Fin (2 ^ p * w), x (dst i) = false) :
    ∃ y : Fin m → Bool,
      (revCopyCircuit hw src dst hdisj).eval (ket x) = ket y ∧
      (∀ j, j ∉ Finset.univ.image dst → y j = x j) ∧
      readStr y dst = revStr (readStr x src) := by
  let revIdx : Fin (2 ^ p * w) → Fin (2 ^ p * w) := fun t ↦
    let k := t.val / w
    let c := t.val % w
    have hk : k < 2 ^ p := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using t.isLt)
    have hc : c < w := Nat.mod_lt _ hw
    have hp1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    ⟨(2 ^ p - 1 - k) * w + c, by
      have h1 : 2 ^ p - 1 - k < 2 ^ p :=
        Nat.lt_of_le_of_lt (Nat.sub_le ..) (Nat.sub_lt hp1 Nat.zero_lt_one)
      have h2 : (2 ^ p - 1 - k) * w + w ≤ 2 ^ p * w := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right w (by omega)
      omega⟩
  have hrev_inj : Function.Injective revIdx := fun a b hab ↦ by
    have hval : (2 ^ p - 1 - a.val / w) * w + a.val % w =
        (2 ^ p - 1 - b.val / w) * w + b.val % w := Fin.mk.inj hab
    have hmod := congrArg (· % w) hval
    have hdiv := congrArg (· / w) hval
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt (Nat.mod_lt a.val hw), Nat.mod_eq_of_lt (Nat.mod_lt b.val hw)] at hmod
    rw [Nat.add_comm _ (a.val % w), Nat.add_comm _ (b.val % w),
      Nat.add_mul_div_right _ _ hw, Nat.add_mul_div_right _ _ hw,
      Nat.div_eq_of_lt (Nat.mod_lt a.val hw), Nat.div_eq_of_lt (Nat.mod_lt b.val hw),
      zero_add, zero_add] at hdiv
    have hka : a.val / w < 2 ^ p := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using a.isLt)
    have hkb : b.val / w < 2 ^ p := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using b.isLt)
    have hk_eq : a.val / w = b.val / w := by omega
    exact Fin.ext (by rw [← Nat.div_add_mod a.val w, ← Nat.div_add_mod b.val w, hk_eq, hmod])
  let cs : Fin (2 ^ p * w) → LayeredCircuit m := fun t ↦
    cnotGate (src (revIdx t)) (dst t) (ne_of_disjoint_image hdisj _ _)
  let W : Fin (2 ^ p * w) → Finset (Fin m) := fun t ↦ {src (revIdx t), dst t}
  have hW_disj : ∀ a b, a ≠ b → Disjoint (W a) (W b) := fun a b hne ↦ by
    refine Finset.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
    simp only [W, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
    rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
    · exact hne (hrev_inj (src.injective h))
    · exact ne_of_disjoint_image hdisj _ _ h
    · exact ne_of_disjoint_image hdisj _ _ h.symm
    · exact hne (dst.injective h)
  unfold revCopyCircuit
  obtain ⟨y, hy_eval, hy_off, hy_in⟩ := eval_parList_disjoint_ket cs _ W
    (fun t j hj ↦ by simpa [cs, W, wireSet_cnotGate] using hj) hW_disj x
    (fun t ↦ ⟨Function.update x (dst t) (x (dst t) ^^ x (src (revIdx t))),
      eval_cnotGate_ket _ _ _ x, fun j hj ↦ Function.update_of_ne
        (fun h ↦ hj (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) _ x⟩)
  refine ⟨y, hy_eval, ?_, ?_⟩
  · intro j hj
    by_cases hW : ∃ t, j ∈ W t
    · rcases hW with ⟨t, hjt⟩
      obtain ⟨yt, hyt_eval, hy_eq⟩ := hy_in t j hjt
      have hyt := congrFun (ket_injective (hyt_eval.symm.trans (eval_cnotGate_ket _ _ _ x))) j
      rw [hy_eq, hyt, Function.update_of_ne (ne_of_notMem_image hj t).symm]
    · push Not at hW; exact hy_off j hW
  · funext k c
    let t : Fin (2 ^ p * w) := ⟨k.val * w + c.val, by
      have h1 : k.val * w + w ≤ 2 ^ p * w := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right w k.isLt
      omega⟩
    have ht_dst : dst t = embRow dst k c := rfl
    have hrev_t : revIdx t = ⟨(2 ^ p - 1 - k.val) * w + c.val, by
        have h1 : (2 ^ p - 1 - k.val) * w + w ≤ 2 ^ p * w := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right w (by omega)
        omega⟩ := by
      have hw0 : 0 < w := Nat.zero_lt_of_lt c.isLt
      apply Fin.ext
      dsimp only [revIdx, t]
      have hdiv : (k.val * w + c.val) / w = k.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw0, Nat.div_eq_of_lt c.isLt, zero_add]
      have hmod : (k.val * w + c.val) % w = c.val := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt c.isLt]
      change (2 ^ p - 1 - (k.val * w + c.val) / w) * w + (k.val * w + c.val) % w = _
      rw [hdiv, hmod]
    obtain ⟨yt, hyt_eval, hy_eq⟩ := hy_in t (dst t)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hyt := congrFun (ket_injective (hyt_eval.symm.trans (eval_cnotGate_ket _ _ _ x))) (dst t)
    rw [readStr_apply, revStr_apply, readStr_apply]
    simp only [← ht_dst, hy_eq, hyt, Function.update_self, hclean t, Bool.false_xor, hrev_t]
    rfl

/-- Total scratch ancillas for `uRhoCircuit` (`yCopy` + `rotAnc` + `fpmAnc`). -/
def uRhoAncSize (p w : ℕ) : ℕ := 2 ^ p * w + 2 ^ p * w + fpmAncSize p w

/-- **Oracle $U_\rho$ for Longest Palindromic Substring** (`arXiv:2309.01250`, Section 5,
`main.tex:566-577`): rotates `x` leftward by `i`, copies its character-reversal into `yCopy`,
rotates `yCopy` rightward by `d % 2^p`, runs `FPM`, and uncomputes all temporary state. Cleanly
XORs `rhoPred x i d` into `out` (for `d ≤ 2^p`) in depth `O(log² n + log n · log w)`. -/
noncomputable def uRhoCircuit {m p w : ℕ} (hw : 1 ≤ w)
    (iReg : Fin p ↪ Fin m) (xStr : Fin (2 ^ p * w) ↪ Fin m)
    (dReg : Fin (p + 1) ↪ Fin m) (out : Fin m)
    (anc : Fin (uRhoAncSize p w) ↪ Fin m)
    (hix : Disjoint (Finset.univ.image iReg) (Finset.univ.image xStr))
    (hid : Disjoint (Finset.univ.image iReg) (Finset.univ.image dReg))
    (hio : out ∉ Finset.univ.image iReg)
    (hia : Disjoint (Finset.univ.image iReg) (Finset.univ.image anc))
    (hxd : Disjoint (Finset.univ.image xStr) (Finset.univ.image dReg))
    (hxo : out ∉ Finset.univ.image xStr)
    (hxa : Disjoint (Finset.univ.image xStr) (Finset.univ.image anc))
    (hdo : out ∉ Finset.univ.image dReg)
    (hda : Disjoint (Finset.univ.image dReg) (Finset.univ.image anc))
    (hao : out ∉ Finset.univ.image anc) : LayeredCircuit m :=
  let o1 := 2 ^ p * w
  let o2 := o1 + 2 ^ p * w
  let yCopy : Fin (2 ^ p * w) ↪ Fin m := embSlice anc 0 (by dsimp only [uRhoAncSize]; omega)
  let rotAnc : Fin (2 ^ p * w) ↪ Fin m := embSlice anc o1 (by dsimp only [uRhoAncSize, o1]; omega)
  let fpmAnc : Fin (fpmAncSize p w) ↪ Fin m :=
    embSlice anc o2 (by dsimp only [uRhoAncSize, o1, o2]; omega)
  let dLow : Fin p ↪ Fin m := embSlice dReg 0 (by omega)
  let cRotI := (rotCircuit iReg xStr rotAnc hix
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hia)
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hxa)).inv
  let cRev := revCopyCircuit hw xStr yCopy
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hxa)
  let cRotD := rotCircuit dLow yCopy rotAnc
    (Disjoint.mono (image_embSlice_subset dReg _ _) (image_embSlice_subset anc _ _) hda)
    (Disjoint.mono (image_embSlice_subset dReg _ _) (image_embSlice_subset anc _ _) hda)
    (disjoint_embSlice anc (off₁ := 0) (B₁ := o1) (off₂ := o1) (B₂ := 2 ^ p * w) _ _ (by omega))
  let prep := LayeredCircuit.seq cRotI (LayeredCircuit.seq cRev cRotD)
  let cFpm := fpmCircuit hw xStr yCopy dReg out fpmAnc
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hxa) hxd hxo
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hxa)
    (Disjoint.mono_left (image_embSlice_subset anc _ _) hda.symm)
    (fun hm ↦ hao (image_embSlice_subset anc _ _ hm))
    (disjoint_embSlice anc (off₁ := 0) (B₁ := o1) (off₂ := o2) (B₂ := fpmAncSize p w) _ _
      (by dsimp only [o1, o2]; omega))
    hdo (Disjoint.mono_right (image_embSlice_subset anc _ _) hda)
    (fun hm ↦ hao (image_embSlice_subset anc _ _ hm))
  let _ := hid; let _ := hio
  LayeredCircuit.seq prep (LayeredCircuit.seq cFpm prep.inv)

/-- Depth bound of `uRhoCircuit` ($U_\rho$, `main.tex:576`): `O(log² n + log n · log w)`. -/
theorem depth_uRhoCircuit_le {m p w : ℕ} (hw : 1 ≤ w)
    (iReg : Fin p ↪ Fin m) (xStr : Fin (2 ^ p * w) ↪ Fin m)
    (dReg : Fin (p + 1) ↪ Fin m) (out : Fin m)
    (anc : Fin (uRhoAncSize p w) ↪ Fin m)
    (hix : Disjoint (Finset.univ.image iReg) (Finset.univ.image xStr))
    (hid : Disjoint (Finset.univ.image iReg) (Finset.univ.image dReg))
    (hio : out ∉ Finset.univ.image iReg)
    (hia : Disjoint (Finset.univ.image iReg) (Finset.univ.image anc))
    (hxd : Disjoint (Finset.univ.image xStr) (Finset.univ.image dReg))
    (hxo : out ∉ Finset.univ.image xStr)
    (hxa : Disjoint (Finset.univ.image xStr) (Finset.univ.image anc))
    (hdo : out ∉ Finset.univ.image dReg)
    (hda : Disjoint (Finset.univ.image dReg) (Finset.univ.image anc))
    (hao : out ∉ Finset.univ.image anc) :
    (uRhoCircuit hw iReg xStr dReg out anc hix hid hio hia hxd hxo hxa hdo hda hao).depth ≤
      8 * p ^ 2 + 8 * p * Nat.clog 2 w + 42 * p + 2 * Nat.clog 2 w + 25 := by
  simp only [uRhoCircuit, LayeredCircuit.depth_seq, LayeredCircuit.depth_inv]
  have h1 := depth_rotCircuit_poly_le hw iReg xStr
    (embSlice anc (2 ^ p * w) (by dsimp only [uRhoAncSize]; omega)) hix
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hia)
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hxa)
  have h2 := depth_revCopyCircuit_le hw xStr (embSlice anc 0 (by dsimp only [uRhoAncSize]; omega))
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hxa)
  have h3 := depth_rotCircuit_poly_le hw (embSlice dReg 0 (by omega))
    (embSlice anc 0 (by dsimp only [uRhoAncSize]; omega))
    (embSlice anc (2 ^ p * w) (by dsimp only [uRhoAncSize]; omega))
    (Disjoint.mono (image_embSlice_subset dReg _ _) (image_embSlice_subset anc _ _) hda)
    (Disjoint.mono (image_embSlice_subset dReg _ _) (image_embSlice_subset anc _ _) hda)
    (disjoint_embSlice anc (off₁ := 0) (B₁ := 2 ^ p * w) (off₂ := 2 ^ p * w) (B₂ := 2 ^ p * w)
      _ _ (by omega))
  have h4 := depth_fpmCircuit_le hw xStr (embSlice anc 0 (by dsimp only [uRhoAncSize]; omega))
    dReg out (embSlice anc (2 ^ p * w + 2 ^ p * w) (by dsimp only [uRhoAncSize]; omega))
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hxa) hxd hxo
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hxa)
    (Disjoint.mono_left (image_embSlice_subset anc _ _) hda.symm)
    (fun hm ↦ hao (image_embSlice_subset anc _ _ hm))
    (disjoint_embSlice anc (off₁ := 0) (B₁ := 2 ^ p * w) (off₂ := 2 ^ p * w + 2 ^ p * w)
      (B₂ := fpmAncSize p w) _ _ (by omega))
    hdo (Disjoint.mono_right (image_embSlice_subset anc _ _) hda)
    (fun hm ↦ hao (image_embSlice_subset anc _ _ hm))
  linarith

/-- Exact computational-basis action of `uRhoCircuit` ($U_\rho$): computes `rhoPred x i d`. -/
theorem eval_uRhoCircuit_ket {m p w : ℕ} (hw : 1 ≤ w)
    (iReg : Fin p ↪ Fin m) (xStr : Fin (2 ^ p * w) ↪ Fin m)
    (dReg : Fin (p + 1) ↪ Fin m) (out : Fin m)
    (anc : Fin (uRhoAncSize p w) ↪ Fin m)
    (hix : Disjoint (Finset.univ.image iReg) (Finset.univ.image xStr))
    (hid : Disjoint (Finset.univ.image iReg) (Finset.univ.image dReg))
    (hio : out ∉ Finset.univ.image iReg)
    (hia : Disjoint (Finset.univ.image iReg) (Finset.univ.image anc))
    (hxd : Disjoint (Finset.univ.image xStr) (Finset.univ.image dReg))
    (hxo : out ∉ Finset.univ.image xStr)
    (hxa : Disjoint (Finset.univ.image xStr) (Finset.univ.image anc))
    (hdo : out ∉ Finset.univ.image dReg)
    (hda : Disjoint (Finset.univ.image dReg) (Finset.univ.image anc))
    (hao : out ∉ Finset.univ.image anc)
    (x : Fin m → Bool) (hclean : ∀ i : Fin (uRhoAncSize p w), x (anc i) = false)
    (hd : decodeBits (x ∘ dReg) ≤ 2 ^ p) :
    (uRhoCircuit hw iReg xStr dReg out anc hix hid hio hia hxd hxo hxa hdo hda hao).eval (ket x) =
      ket (Function.update x out (x out ^^
        rhoPred (readStr x xStr) (decodeBits (x ∘ iReg)) (decodeBits (x ∘ dReg)))) := by
  let o1 := 2 ^ p * w
  let o2 := o1 + 2 ^ p * w
  let yCopy : Fin (2 ^ p * w) ↪ Fin m := embSlice anc 0 (by dsimp only [uRhoAncSize]; omega)
  let rotAnc : Fin (2 ^ p * w) ↪ Fin m := embSlice anc o1 (by dsimp only [uRhoAncSize, o1]; omega)
  let fpmAnc : Fin (fpmAncSize p w) ↪ Fin m :=
    embSlice anc o2 (by dsimp only [uRhoAncSize, o1, o2]; omega)
  let dLow : Fin p ↪ Fin m := embSlice dReg 0 (by omega)
  let cRotI := (rotCircuit iReg xStr rotAnc hix
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hia)
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hxa)).inv
  let cRev := revCopyCircuit hw xStr yCopy
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hxa)
  let cRotD := rotCircuit dLow yCopy rotAnc
    (Disjoint.mono (image_embSlice_subset dReg _ _) (image_embSlice_subset anc _ _) hda)
    (Disjoint.mono (image_embSlice_subset dReg _ _) (image_embSlice_subset anc _ _) hda)
    (disjoint_embSlice anc (off₁ := 0) (B₁ := o1) (off₂ := o1) (B₂ := 2 ^ p * w) _ _ (by omega))
  let prep := LayeredCircuit.seq cRotI (LayeredCircuit.seq cRev cRotD)
  obtain ⟨y1, hy1_eval, hy1_off, hy1_rot⟩ := eval_rotCircuit_inv_ket iReg xStr rotAnc hix
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hia)
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hxa)
    x (fun i ↦ by rw [embSlice_apply]; exact hclean _)
  have hy1_anc : ∀ i : Fin (uRhoAncSize p w), y1 (anc i) = false := fun i ↦ by
    rw [hy1_off _ fun hm ↦ Finset.disjoint_left.mp hxa hm
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)), hclean i]
  obtain ⟨y2, hy2_eval, hy2_off, hy2_rev⟩ := eval_revCopyCircuit_ket hw xStr yCopy
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hxa)
    y1 (fun i ↦ by rw [embSlice_apply]; exact hy1_anc _)
  have hy2_rotAnc : ∀ i : Fin (2 ^ p * w), y2 (rotAnc i) = false := fun i ↦ by
    rw [hy2_off _ fun hm ↦ Finset.disjoint_left.mp
          (disjoint_embSlice anc (off₁ := 0) (B₁ := o1) (off₂ := o1) (B₂ := 2 ^ p * w) _ _
            (by omega)) hm (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
      embSlice_apply, hy1_anc _]
  obtain ⟨y3, hy3_eval, hy3_off, hy3_rot⟩ := eval_rotCircuit_ket dLow yCopy rotAnc
    (Disjoint.mono (image_embSlice_subset dReg _ _) (image_embSlice_subset anc _ _) hda)
    (Disjoint.mono (image_embSlice_subset dReg _ _) (image_embSlice_subset anc _ _) hda)
    (disjoint_embSlice anc (off₁ := 0) (B₁ := o1) (off₂ := o1) (B₂ := 2 ^ p * w) _ _ (by omega))
    y2 hy2_rotAnc
  have hprep_eval : prep.eval (ket x) = ket y3 := by
    simp only [prep, cRotI, cRev, cRotD, LayeredCircuit.eval_seq]
    rw [hy1_eval, hy2_eval, hy3_eval]
  have hy3_x : readStr y3 xStr = rotLeft (readStr x xStr) (decodeBits (x ∘ iReg)) := by
    rw [readStr_eq_of_eq_on (fun j hj ↦ by
          rw [hy3_off j fun hm ↦ Finset.disjoint_left.mp hxa hj (image_embSlice_subset anc _ _ hm),
            hy2_off j fun hm ↦ Finset.disjoint_left.mp hxa hj (image_embSlice_subset anc _ _ hm)]),
      hy1_rot]
  have hy2_d : y2 ∘ dReg = x ∘ dReg := funext fun i ↦ by
    rw [Function.comp_apply,
      hy2_off _ fun hm ↦ Finset.disjoint_left.mp hda
        (Finset.mem_image_of_mem _ (Finset.mem_univ i)) (image_embSlice_subset anc _ _ hm),
      hy1_off _ fun hm ↦ Finset.disjoint_left.mp hxd hm
        (Finset.mem_image_of_mem _ (Finset.mem_univ i))]
    rfl
  have hy2_dLow : y2 ∘ dLow = x ∘ dLow := funext fun i ↦ by
    simpa [Function.comp_apply, dLow, embSlice_apply] using
      congrFun hy2_d ⟨0 + i.val, by omega⟩
  have hy3_y : readStr y3 yCopy =
      rotRight (revStr (rotLeft (readStr x xStr) (decodeBits (x ∘ iReg))))
        (decodeBits (x ∘ dReg)) := by
    rw [hy3_rot, hy2_rev, hy1_rot, hy2_dLow, decodeBits_embSlice_zero_eq_mod, rotRight_mod]
  have hy3_d : y3 ∘ dReg = x ∘ dReg := funext fun i ↦ by
    rw [Function.comp_apply,
      hy3_off _ fun hm ↦ Finset.disjoint_left.mp hda
        (Finset.mem_image_of_mem _ (Finset.mem_univ i)) (image_embSlice_subset anc _ _ hm)]
    exact congrFun hy2_d i
  have hy3_fpm : ∀ i : Fin (fpmAncSize p w), y3 (fpmAnc i) = false := fun i ↦ by
    have hnot : fpmAnc i ∉ Finset.univ.image yCopy := fun hm ↦
      Finset.disjoint_left.mp (disjoint_embSlice anc (off₁ := 0) (B₁ := o1) (off₂ := o2)
        (B₂ := fpmAncSize p w) _ _ (by dsimp only [o1, o2]; omega)) hm
        (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    rw [hy3_off _ hnot, hy2_off _ hnot, embSlice_apply, hy1_anc _]
  have hout_not : out ∉ prep.wireSet := by
    intro hm
    simp only [prep, cRotI, cRev, cRotD, LayeredCircuit.wireSet_seq, LayeredCircuit.wireSet_inv,
      Finset.mem_union] at hm
    rcases hm with h1 | (h2 | h3)
    · have hs := wireSet_rotCircuit_subset iReg xStr rotAnc hix
        (Disjoint.mono_right (image_embSlice_subset anc _ _) hia)
        (Disjoint.mono_right (image_embSlice_subset anc _ _) hxa) h1
      simp only [Finset.mem_union] at hs
      rcases hs with (h | h) | h
      · exact hio h
      · exact hxo h
      · exact hao (image_embSlice_subset anc _ _ h)
    · have hs := wireSet_revCopyCircuit_subset hw xStr yCopy
        (Disjoint.mono_right (image_embSlice_subset anc _ _) hxa) h2
      rcases Finset.mem_union.mp hs with h | h
      · exact hxo h
      · exact hao (image_embSlice_subset anc _ _ h)
    · have hs := wireSet_rotCircuit_subset dLow yCopy rotAnc
        (Disjoint.mono (image_embSlice_subset dReg _ _) (image_embSlice_subset anc _ _) hda)
        (Disjoint.mono (image_embSlice_subset dReg _ _) (image_embSlice_subset anc _ _) hda)
        (disjoint_embSlice anc (off₁ := 0) (B₁ := o1) (off₂ := o1) (B₂ := 2 ^ p * w) _ _
          (by omega)) h3
      simp only [Finset.mem_union] at hs
      rcases hs with (h | h) | h
      · exact hdo (image_embSlice_subset dReg _ _ h)
      · exact hao (image_embSlice_subset anc _ _ h)
      · exact hao (image_embSlice_subset anc _ _ h)
  have hFpm := eval_fpmCircuit_ket hw xStr yCopy dReg out fpmAnc
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hxa) hxd hxo
    (Disjoint.mono_right (image_embSlice_subset anc _ _) hxa)
    (Disjoint.mono_left (image_embSlice_subset anc _ _) hda.symm)
    (fun hm ↦ hao (image_embSlice_subset anc _ _ hm))
    (disjoint_embSlice anc (off₁ := 0) (B₁ := o1) (off₂ := o2) (B₂ := fpmAncSize p w) _ _
      (by dsimp only [o1, o2]; omega))
    hdo (Disjoint.mono_right (image_embSlice_subset anc _ _) hda)
    (fun hm ↦ hao (image_embSlice_subset anc _ _ hm)) y3 hy3_fpm (by rwa [hy3_d])
  rw [hy3_x, hy3_y, hy3_d, ← rhoPred_eq_fpm_rotRight_revStr _ _ hd] at hFpm
  have ⟨hupd, hy3o⟩ := eval_ket_update_of_notMem_wireSet hout_not hprep_eval
    (x out ^^ rhoPred (readStr x xStr) (decodeBits (x ∘ iReg)) (decodeBits (x ∘ dReg)))
  dsimp only [uRhoCircuit]
  simp only [LayeredCircuit.eval_seq]
  rw [hy1_eval, hy2_eval, hy3_eval, hFpm, hy3o, ← hupd, LayeredCircuit.eval_inv_eval]

/-- Phase-kickback oracle $P_\rho$ (`depth = uRhoCircuit.depth + 4`). -/
noncomputable def pRhoCircuit {m p w : ℕ} (hw : 1 ≤ w)
    (iReg : Fin p ↪ Fin m) (xStr : Fin (2 ^ p * w) ↪ Fin m)
    (dReg : Fin (p + 1) ↪ Fin m) (out : Fin m)
    (anc : Fin (uRhoAncSize p w) ↪ Fin m)
    (hix : Disjoint (Finset.univ.image iReg) (Finset.univ.image xStr))
    (hid : Disjoint (Finset.univ.image iReg) (Finset.univ.image dReg))
    (hio : out ∉ Finset.univ.image iReg)
    (hia : Disjoint (Finset.univ.image iReg) (Finset.univ.image anc))
    (hxd : Disjoint (Finset.univ.image xStr) (Finset.univ.image dReg))
    (hxo : out ∉ Finset.univ.image xStr)
    (hxa : Disjoint (Finset.univ.image xStr) (Finset.univ.image anc))
    (hdo : out ∉ Finset.univ.image dReg)
    (hda : Disjoint (Finset.univ.image dReg) (Finset.univ.image anc))
    (hao : out ∉ Finset.univ.image anc) : LayeredCircuit m :=
  phaseKickback (uRhoCircuit hw iReg xStr dReg out anc hix hid hio hia hxd hxo hxa hdo hda hao) out

theorem depth_pRhoCircuit_le {m p w : ℕ} (hw : 1 ≤ w)
    (iReg : Fin p ↪ Fin m) (xStr : Fin (2 ^ p * w) ↪ Fin m)
    (dReg : Fin (p + 1) ↪ Fin m) (out : Fin m)
    (anc : Fin (uRhoAncSize p w) ↪ Fin m)
    (hix : Disjoint (Finset.univ.image iReg) (Finset.univ.image xStr))
    (hid : Disjoint (Finset.univ.image iReg) (Finset.univ.image dReg))
    (hio : out ∉ Finset.univ.image iReg)
    (hia : Disjoint (Finset.univ.image iReg) (Finset.univ.image anc))
    (hxd : Disjoint (Finset.univ.image xStr) (Finset.univ.image dReg))
    (hxo : out ∉ Finset.univ.image xStr)
    (hxa : Disjoint (Finset.univ.image xStr) (Finset.univ.image anc))
    (hdo : out ∉ Finset.univ.image dReg)
    (hda : Disjoint (Finset.univ.image dReg) (Finset.univ.image anc))
    (hao : out ∉ Finset.univ.image anc) :
    (pRhoCircuit hw iReg xStr dReg out anc hix hid hio hia hxd hxo hxa hdo hda hao).depth ≤
      8 * p ^ 2 + 8 * p * Nat.clog 2 w + 42 * p + 2 * Nat.clog 2 w + 29 := by
  simp only [pRhoCircuit, depth_phaseKickback]
  have h := depth_uRhoCircuit_le hw iReg xStr dReg out anc hix hid hio hia hxd hxo hxa hdo hda hao
  omega

theorem eval_pRhoCircuit_ket {m p w : ℕ} (hw : 1 ≤ w)
    (iReg : Fin p ↪ Fin m) (xStr : Fin (2 ^ p * w) ↪ Fin m)
    (dReg : Fin (p + 1) ↪ Fin m) (out : Fin m)
    (anc : Fin (uRhoAncSize p w) ↪ Fin m)
    (hix : Disjoint (Finset.univ.image iReg) (Finset.univ.image xStr))
    (hid : Disjoint (Finset.univ.image iReg) (Finset.univ.image dReg))
    (hio : out ∉ Finset.univ.image iReg)
    (hia : Disjoint (Finset.univ.image iReg) (Finset.univ.image anc))
    (hxd : Disjoint (Finset.univ.image xStr) (Finset.univ.image dReg))
    (hxo : out ∉ Finset.univ.image xStr)
    (hxa : Disjoint (Finset.univ.image xStr) (Finset.univ.image anc))
    (hdo : out ∉ Finset.univ.image dReg)
    (hda : Disjoint (Finset.univ.image dReg) (Finset.univ.image anc))
    (hao : out ∉ Finset.univ.image anc)
    (x : Fin m → Bool) (hx0 : x out = false)
    (hclean : ∀ i : Fin (uRhoAncSize p w), x (anc i) = false)
    (hd : decodeBits (x ∘ dReg) ≤ 2 ^ p) :
    (pRhoCircuit hw iReg xStr dReg out anc hix hid hio hia hxd hxo hxa hdo hda hao).eval (ket x) =
      (if rhoPred (readStr x xStr) (decodeBits (x ∘ iReg)) (decodeBits (x ∘ dReg))
        then (-1 : ℂ) else 1) • ket x := by
  refine eval_phaseKickback_ket _ out hx0 fun c ↦ ?_
  have hcl : ∀ i : Fin (uRhoAncSize p w), Function.update x out c (anc i) = false := fun i ↦ by
    rw [Function.update_of_ne (ne_of_notMem_image hao i), hclean i]
  have hd_u : Function.update x out c ∘ dReg = x ∘ dReg := funext fun i ↦ by
    rw [Function.comp_apply, Function.update_of_ne (ne_of_notMem_image hdo i)]; rfl
  have hi_u : Function.update x out c ∘ iReg = x ∘ iReg := funext fun i ↦ by
    rw [Function.comp_apply, Function.update_of_ne (ne_of_notMem_image hio i)]; rfl
  have hx_u : readStr (Function.update x out c) xStr = readStr x xStr := readStr_eq_of_eq_on
    fun j hj ↦ Function.update_of_ne (fun h : j = out ↦ hxo (h ▸ hj)) _ _
  have hU := eval_uRhoCircuit_ket hw iReg xStr dReg out anc hix hid hio hia hxd hxo hxa
    hdo hda hao (Function.update x out c) hcl (by rwa [hd_u])
  simpa [Function.update_idem, Function.update_self, hd_u, hi_u, hx_u] using hU

end

end Papers.arxiv_2309_01250
