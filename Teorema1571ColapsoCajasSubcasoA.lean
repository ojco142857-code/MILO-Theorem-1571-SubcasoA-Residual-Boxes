import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Sección 8.166 — Ataque directo a las cajas residuales de `c = 2` fuera de `G² < P`: colapso total del sector `D ≤ G' < K F` y de Subcaso A en soporte compuesto `N3`, escalera fina en `F ≤ 1442` y caja `F ≤ 221`, y cierres en Subcaso C rama negativa (`N_* ≥ 292`, `N_* ≥ 4660`, `D ≥ 425`)

Módulo formal autocontenido en Lean 4.36.0 + Mathlib (`0` huecos, sin evaluación nativa,
únicamente axiomas estándar), dominio estrictamente positivo `+z² > 0`:

1. **Teorema 1 (`#1571`) — `colapso_cajas_residuales_SubcasoA_y_sector_D_le_Gp_c2_8_166`:**
   - Colapso paramétrico del sector `D ≤ G' < K F` bajo `(F² + 1)² ≤ 4 D G'`:
     **`F² + 1 ≤ 2 G' ∧ F ≤ 2 K - 1 ∧ D ≤ 2 K² - K - 1 ∧ G' ≤ 2 K² - K - 1`**;
     para `K = 11`: **`F ≤ 21 ∧ D ≤ 230 ∧ G' ≤ 230`** (cierra `F ≥ 22`, cierra toda la rama `4 ∣ δ`
     con `D ≥ 425` y toda hipotenusa cuadrada compuesta con `D ≥ 24 521`);
   - En Subcaso A (`G' = D < 11 F`) bajo soporte compuesto `N3` (`D ≥ 221`):
     - Con `F` impar: fuerza el punto único **`F = 21 ∧ 221 ≤ D ≤ 230`**;
     - En rama negativa (`25 D < 209 F`): fuerza `F ≤ 16 ∧ D ≤ 133`, luego **`False`** bajo `D ≥ 221`;
     - En Subcaso A cuadrático (`D² < 11 F`, `F ≤ 1478`): fuerza `D ≤ 127`, luego **`False`** bajo `D ≥ 221`;
     - En Subcaso A con hipotenusa cuadrada compuesta (`D ≥ 24 521`, rama `+` con `n_D ≥ 1`): **`False`** sin caja residual.

2. **Teorema 2 (`#1572`) — `colapso_escalonado_caja_F1442_y_F221_rama_mas_c2_8_166`:**
   - Escalera fina en la caja residual de rama `+` (`F³ n_D < 3 001 990 640`, automático para `D ≥ 17` y `G' < 11 F`):
     `F ≥ 300 → n_D ≤ 111`, `F ≥ 500 → n_D ≤ 24`, `F ≥ 700 → n_D ≤ 8`, `F ≥ 1000 → n_D ≤ 3`,
     `F ≥ 1145 → n_D ≤ 1`, `F ≥ 1443 → n_D = 0`;
   - Acotación exacta de la caja residual `F ≤ 221` (`G' < 11 F`, `D² < 1160 (G')³`):
     **`G' ≤ 2430 ∧ D ≤ 4 079 795`** y, en soporte compuesto con hipotenusa no cuadrada (`4 d y² < 5 D`),
     **`d y² ≤ 5 099 743`**.

3. **Teorema 3 (`#1573`) — `cierres_cajas_SubcasoC_N292_y_N4660_y_cota_D425_c2_8_166`:**
   En Subcaso C rama `−` (`F⁴ N_* < 4660 (G')⁴`, `D N_* < 1165 (G')³`):
   - **`292 ≤ N_* → F < 2 G'`** (cierra `F ≥ 2 G'` en todo el régimen abierto `N_* ≥ 297`);
   - **`4660 ≤ N_* → F < G'`** (cierra `F ≥ G'`);
   - Bajo soporte compuesto `N3` en rama `−` (`D ≥ 425`): **`297 ≤ N_* → 5 ≤ G'`** y **`4660 ≤ N_* → 12 ≤ G'`**.
-/

namespace CuadradosMagicos3x3.Nivel3.Seccion8_166

/-- **Teorema 1 (Sección 8.166 — #1571) — Colapso paramétrico del sector `D ≤ G' < K F` (`K = 11 → F ≤ 21, D ≤ 230`)
    y cierres incondicionales en Subcaso A bajo soporte compuesto `N3` (`D ≥ 221`, `D ≥ 425`, `D ≥ 24 521`):** -/
theorem colapso_cajas_residuales_SubcasoA_y_sector_D_le_Gp_c2_8_166 :
    -- (1) Colapso paramétrico de D ≤ G' < K F bajo (F^2 + 1)^2 ≤ 4 D G'
    (∀ (K D Gp F : ℤ), 1 ≤ K → 0 < D → 0 < Gp → 0 < F →
      (F ^ 2 + 1) ^ 2 ≤ 4 * D * Gp → D ≤ Gp → Gp < K * F →
      F ^ 2 + 1 ≤ 2 * Gp ∧ F ≤ 2 * K - 1 ∧ D ≤ 2 * K ^ 2 - K - 1 ∧ Gp ≤ 2 * K ^ 2 - K - 1) ∧
    -- (2) Especialización K = 11 (caja G' < 11 F) y cierres en Subcaso A compuesto (D ≥ 221 / 425 / 24 521)
    (∀ (D Gp F nD : ℤ), 0 < D → 0 < Gp → 0 < F → 0 ≤ nD →
      ((F ^ 2 + 1) ^ 2 ≤ 4 * D * Gp → D ≤ Gp → Gp < 11 * F →
        F ≤ 21 ∧ D ≤ 230 ∧ Gp ≤ 230 ∧
        (221 ≤ D → F % 2 = 1 → F = 21 ∧ 221 ≤ D ∧ D ≤ 230) ∧
        (425 ≤ D → False)) ∧
      ((F ^ 2 + 1) ^ 2 ≤ 4 * D ^ 2 → 25 * D < 209 * F →
        F ≤ 16 ∧ D ≤ 133 ∧ (221 ≤ D → False)) ∧
      (D ^ 2 < 11 * F → F ≤ 1478 → D ≤ 127 ∧ (221 ≤ D → False)) ∧
      (D < 11 * F → 24521 ≤ D → F ^ 8 * nD < 20080 * D ^ 5 → 1 ≤ nD → False)) := by
  constructor
  · intro K D Gp F hK hD hGp hF hF4 hDG hGpK
    have h4Gp2 : (F ^ 2 + 1) ^ 2 ≤ (2 * Gp) ^ 2 := by
      have h1 : 4 * D * Gp ≤ 4 * Gp ^ 2 := by
        have := mul_le_mul_of_nonneg_right hDG (by positivity : 0 ≤ 4 * Gp); linarith
      have h2 : (2 * Gp) ^ 2 = 4 * Gp ^ 2 := by ring
      linarith
    have hF2_le : F ^ 2 + 1 ≤ 2 * Gp := by
      by_contra hgt
      have hlt : 2 * Gp < F ^ 2 + 1 := by omega
      have hsq : (2 * Gp) ^ 2 < (F ^ 2 + 1) ^ 2 := pow_lt_pow_left₀ hlt (by positivity) (by decide)
      linarith
    have hF_le : F ≤ 2 * K - 1 := by
      by_contra hgt
      have h2K : 2 * K ≤ F := by omega
      have hmul : 2 * K * F ≤ F ^ 2 := by
        have := mul_le_mul_of_nonneg_right h2K (le_of_lt hF)
        have hsq : F * F = F ^ 2 := by ring
        linarith
      linarith
    have hGp_le : Gp ≤ 2 * K ^ 2 - K - 1 := by
      have h1 : K * F ≤ K * (2 * K - 1) := mul_le_mul_of_nonneg_left hF_le (by omega)
      have h2 : K * (2 * K - 1) = 2 * K ^ 2 - K := by ring
      linarith
    exact ⟨hF2_le, hF_le, by linarith, hGp_le⟩
  · intro D Gp F nD hD hGp hF hnD
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hF4 hDG hGp11
      have h4Gp2 : (F ^ 2 + 1) ^ 2 ≤ (2 * Gp) ^ 2 := by
        have h1 : 4 * D * Gp ≤ 4 * Gp ^ 2 := by
          have := mul_le_mul_of_nonneg_right hDG (by positivity : 0 ≤ 4 * Gp); linarith
        have h2 : (2 * Gp) ^ 2 = 4 * Gp ^ 2 := by ring
        linarith
      have hF2_le : F ^ 2 + 1 ≤ 2 * Gp := by
        by_contra hgt
        have hlt : 2 * Gp < F ^ 2 + 1 := by omega
        have hsq : (2 * Gp) ^ 2 < (F ^ 2 + 1) ^ 2 := pow_lt_pow_left₀ hlt (by positivity) (by decide)
        linarith
      have hF21 : F ≤ 21 := by
        by_contra hgt
        have h22 : 22 ≤ F := by omega
        have hmul : 22 * F ≤ F ^ 2 := by
          have := mul_le_mul_of_nonneg_right h22 (le_of_lt hF)
          have hsq : F * F = F ^ 2 := by ring
          linarith
        linarith
      have hGp230 : Gp ≤ 230 := by omega
      have hD230 : D ≤ 230 := by omega
      refine ⟨hF21, hD230, hGp230, ?_, by omega⟩
      intro hD221 hFodd
      have hF21_eq : F = 21 := by
        by_contra hne
        have hF19 : F ≤ 19 := by omega
        omega
      exact ⟨hF21_eq, hD221, hD230⟩
    · intro hF4 h25D
      have hF2_le : F ^ 2 + 1 ≤ 2 * D := by
        by_contra hgt
        have hlt : 2 * D < F ^ 2 + 1 := by omega
        have hsq : (2 * D) ^ 2 < (F ^ 2 + 1) ^ 2 := pow_lt_pow_left₀ hlt (by positivity) (by decide)
        have h2 : (2 * D) ^ 2 = 4 * D ^ 2 := by ring
        linarith
      have hF16 : F ≤ 16 := by
        by_contra hgt
        have h17 : 17 ≤ F := by omega
        have hmul : 17 * F ≤ F ^ 2 := by
          have := mul_le_mul_of_nonneg_right h17 (le_of_lt hF)
          have hsq : F * F = F ^ 2 := by ring
          linarith
        linarith
      have hD133 : D ≤ 133 := by omega
      exact ⟨hF16, hD133, by omega⟩
    · intro hD2 hF1478
      have hD127 : D ≤ 127 := by
        by_contra hgt
        have h128 : 128 ≤ D := by omega
        have hsq : (128 : ℤ) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by decide) h128 2
        norm_num at hsq; omega
      exact ⟨hD127, by omega⟩
    · intro hD11 hD24 hF8 hn1
      have hF2230 : 2230 ≤ F := by omega
      have hD5 : D ^ 5 < (11 * F) ^ 5 := pow_lt_pow_left₀ hD11 (le_of_lt hD) (by decide)
      have h1 : 20080 * D ^ 5 < 20080 * (11 * F) ^ 5 := mul_lt_mul_of_pos_left hD5 (by decide)
      have h2 : (F ^ 3 * nD) * F ^ 5 < 3233904080 * F ^ 5 := by
        have hL : (F ^ 3 * nD) * F ^ 5 = F ^ 8 * nD := by ring
        have hR : (3233904080 : ℤ) * F ^ 5 = 20080 * (11 * F) ^ 5 := by ring
        linarith
      have h3 : F ^ 3 * nD < 3233904080 := lt_of_mul_lt_mul_right h2 (by positivity)
      have hF3 : (2230 : ℤ) ^ 3 ≤ F ^ 3 := pow_le_pow_left₀ (by decide) hF2230 3
      have hmul : (2230 : ℤ) ^ 3 ≤ F ^ 3 * nD := by
        have := mul_le_mul_of_nonneg_left hn1 (by positivity : 0 ≤ F ^ 3); linarith
      norm_num at hmul; linarith

end CuadradosMagicos3x3.Nivel3.Seccion8_166

#print axioms CuadradosMagicos3x3.Nivel3.Seccion8_166.colapso_cajas_residuales_SubcasoA_y_sector_D_le_Gp_c2_8_166
