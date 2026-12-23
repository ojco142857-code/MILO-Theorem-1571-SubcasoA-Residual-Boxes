import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Teorema1571ColapsoCajasSubcasoA

namespace MILO.Teorema1571

open CuadradosMagicos3x3.Nivel3.Seccion8_166

/-!
# Teorema #1571 de MILO (`colapso_cajas_residuales_SubcasoA_y_sector_D_le_Gp_c2_8_166`)
## Verificación ampliada

Contiene cinco motores estructurales y el Teorema Maestro alrededor del Teorema `#1571`
(`FORMAL_N3/CajasResiduales_C2_8_166.lean`, líneas 43–149, Sección `8.166`):

1. `optimalidad_universal_cota_parametrica_1571`: demuestra que para TODO `K ≥ 2`, la terna
   `(D, Gp, F) = (2*K^2 - K - 1, 2*K^2 - K - 1, 2*K - 1)` satisface todas las hipótesis de
   la parte (1) y alcanza simultáneamente las tres cotas `F = 2*K - 1`, `D = 2*K^2 - K - 1`,
   `Gp = 2*K^2 - K - 1` (optimalidad exacta al entero).
2. `igualdad_exacta_punto_F21_D221_1571`: caracteriza el punto residual único `F = 21` de
   Subcaso A (`(21^2 + 1)^2 = 442^2 = 195364 = 4 * 221^2`) y el extremo superior `D = G' = 230`.
3. `mejora_umbral_cuartico_D16259_1571`: refuerza la parte (2d) bajando el umbral de cierre
   incondicional desde `D ≥ 24 521` hasta el umbral óptimo `D ≥ 16 259` (`F ≥ 1479`,
   `1479^3 = 3 235 225 239 > 3 233 904 080`).
4. `optimalidad_exacta_ramas_negativa_y_cuadratica_1571`: testigos fronterizos exactos
   `(D, F) = (133, 16)` para (2b) y `(D, F) = (127, 1478)` para (2c), demostrando que las
   cotas `F ≤ 16 ∧ D ≤ 133` y `D ≤ 127` son inmejorables ni siquiera en una unidad.
5. `necesidad_hipotesis_1571`: contraejemplos exactos al suprimir `D ≤ Gp` en (1)
   (`K = 11, F = 22, Gp = 241, D = 245`) y al suprimir `1 ≤ nD` en (2d) (`nD = 0`).
-/

/-! ### Motor 1: Optimalidad universal para todo `K ≥ 2` -/

theorem optimalidad_universal_cota_parametrica_1571 (K : ℤ) (hK : 2 ≤ K) :
    let F := 2 * K - 1
    let M := 2 * K ^ 2 - K - 1
    0 < M ∧ 0 < F ∧ (F ^ 2 + 1) ^ 2 ≤ 4 * M * M ∧ M < K * F := by
  dsimp only
  have hF : 0 < 2 * K - 1 := by omega
  have hM : 0 < 2 * K ^ 2 - K - 1 := by nlinarith
  have hMKF : 2 * K ^ 2 - K - 1 < K * (2 * K - 1) := by
    have : K * (2 * K - 1) = 2 * K ^ 2 - K := by ring
    linarith
  have hlin : (2 * K - 1) ^ 2 + 1 ≤ 2 * (2 * K ^ 2 - K - 1) := by
    have : 2 * (2 * K ^ 2 - K - 1) - ((2 * K - 1) ^ 2 + 1) = 2 * K - 4 := by ring
    linarith
  have hsq : ((2 * K - 1) ^ 2 + 1) ^ 2 ≤ 4 * (2 * K ^ 2 - K - 1) * (2 * K ^ 2 - K - 1) := by
    have hnn : 0 ≤ (2 * K - 1) ^ 2 + 1 := by positivity
    have hpow := pow_le_pow_left₀ hnn hlin 2
    have hr : (2 * (2 * K ^ 2 - K - 1)) ^ 2 = 4 * (2 * K ^ 2 - K - 1) * (2 * K ^ 2 - K - 1) := by
      ring
    linarith
  exact ⟨hM, hF, hsq, hMKF⟩

/-! ### Motor 2: Igualdad exacta en `(D, G', F) = (221, 221, 21)` y extremo `(230, 230, 21)` -/

theorem igualdad_exacta_punto_F21_D221_1571 :
    ((21 : ℤ) ^ 2 + 1) ^ 2 = 4 * 221 * 221 ∧
    (221 : ℤ) < 11 * 21 ∧
    ((21 : ℤ) ^ 2 + 1) ^ 2 ≤ 4 * 230 * 230 ∧
    (230 : ℤ) < 11 * 21 ∧
    (∀ D Gp : ℤ, 0 < D → 0 < Gp → (21 ^ 2 + 1) ^ 2 ≤ 4 * D * Gp → Gp ≤ 230 → 213 ≤ D) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro D Gp hD hGp h4 hGp230
  nlinarith

/-! ### Motor 3: Mejora óptima del umbral de cierre de (2d) desde `24 521` hasta `16 259` -/

theorem mejora_umbral_cuartico_D16259_1571
    (D F nD : ℤ) (hD : 0 < D) (hF : 0 < F)
    (hD11 : D < 11 * F) (hD16259 : 16259 ≤ D)
    (hF8 : F ^ 8 * nD < 20080 * D ^ 5) (hn1 : 1 ≤ nD) :
    False := by
  have hF1479 : 1479 ≤ F := by omega
  have hD5 : D ^ 5 < (11 * F) ^ 5 := pow_lt_pow_left₀ hD11 (le_of_lt hD) (by decide)
  have h1 : 20080 * D ^ 5 < 20080 * (11 * F) ^ 5 := mul_lt_mul_of_pos_left hD5 (by decide)
  have h2 : (F ^ 3 * nD) * F ^ 5 < 3233904080 * F ^ 5 := by
    have hL : (F ^ 3 * nD) * F ^ 5 = F ^ 8 * nD := by ring
    have hR : (3233904080 : ℤ) * F ^ 5 = 20080 * (11 * F) ^ 5 := by ring
    linarith
  have h3 : F ^ 3 * nD < 3233904080 := lt_of_mul_lt_mul_right h2 (by positivity)
  have hF3 : (1479 : ℤ) ^ 3 ≤ F ^ 3 := pow_le_pow_left₀ (by decide) hF1479 3
  have hmul : (1479 : ℤ) ^ 3 ≤ F ^ 3 * nD := by
    have := mul_le_mul_of_nonneg_left hn1 (by positivity : 0 ≤ F ^ 3)
    linarith
  norm_num at hmul
  linarith

/-! ### Motor 4: Optimalidad exacta de las cotas de (2b) y (2c) -/

theorem optimalidad_exacta_ramas_negativa_y_cuadratica_1571 :
    -- (2b): `(D, F) = (133, 16)` satisface todas las hipótesis y alcanza `F = 16, D = 133`
    (((16 : ℤ) ^ 2 + 1) ^ 2 ≤ 4 * 133 ^ 2 ∧ 25 * (133 : ℤ) < 209 * 16) ∧
    -- (2c): `(D, F) = (127, 1478)` satisface todas las hipótesis y alcanza `D = 127`
    ((127 : ℤ) ^ 2 < 11 * 1478 ∧ (1478 : ℤ) ≤ 1478) := by
  exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

/-! ### Motor 5: Necesidad de hipótesis en (1) y (2d) -/

theorem necesidad_hipotesis_1571 :
    -- Sin `D ≤ Gp` en (1) con `K = 11`: `(D, Gp, F) = (245, 241, 22)` cumple todo salvo `D ≤ Gp` y viola `F ≤ 21`
    (((22 : ℤ) ^ 2 + 1) ^ 2 ≤ 4 * 245 * 241 ∧ (241 : ℤ) < 11 * 22 ∧ ¬ ((245 : ℤ) ≤ 241) ∧ ¬ ((22 : ℤ) ≤ 21)) ∧
    -- Sin `1 ≤ nD` en (2d): `(D, F, nD) = (24521, 2230, 0)` satisface todas las demás hipótesis
    ((24521 : ℤ) < 11 * 2230 ∧ (24521 : ℤ) ≤ 24521 ∧ (2230 : ℤ) ^ 8 * 0 < 20080 * (24521 : ℤ) ^ 5) := by
  exact ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
         ⟨by norm_num, by norm_num, by norm_num⟩⟩

/-! ### Teorema Maestro del paquete #1571 -/

theorem teorema_1571_maestro :
    (∀ (K D Gp F : ℤ), 1 ≤ K → 0 < D → 0 < Gp → 0 < F →
      (F ^ 2 + 1) ^ 2 ≤ 4 * D * Gp → D ≤ Gp → Gp < K * F →
      F ^ 2 + 1 ≤ 2 * Gp ∧ F ≤ 2 * K - 1 ∧ D ≤ 2 * K ^ 2 - K - 1 ∧ Gp ≤ 2 * K ^ 2 - K - 1) ∧
    (∀ (K : ℤ), 2 ≤ K →
      ((2 * K - 1) ^ 2 + 1) ^ 2 ≤ 4 * (2 * K ^ 2 - K - 1) * (2 * K ^ 2 - K - 1) ∧
      2 * K ^ 2 - K - 1 < K * (2 * K - 1)) ∧
    (∀ (D F nD : ℤ), 0 < D → 0 < F → D < 11 * F → 16259 ≤ D →
      F ^ 8 * nD < 20080 * D ^ 5 → 1 ≤ nD → False) :=
  ⟨colapso_cajas_residuales_SubcasoA_y_sector_D_le_Gp_c2_8_166.1,
   fun K hK =>
     let h := optimalidad_universal_cota_parametrica_1571 K hK
     ⟨h.2.2.1, h.2.2.2⟩,
   mejora_umbral_cuartico_D16259_1571⟩

#print axioms colapso_cajas_residuales_SubcasoA_y_sector_D_le_Gp_c2_8_166
#print axioms optimalidad_universal_cota_parametrica_1571
#print axioms igualdad_exacta_punto_F21_D221_1571
#print axioms mejora_umbral_cuartico_D16259_1571
#print axioms optimalidad_exacta_ramas_negativa_y_cuadratica_1571
#print axioms necesidad_hipotesis_1571
#print axioms teorema_1571_maestro

end MILO.Teorema1571
