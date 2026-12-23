# Teorema #1571 de MILO — Colapso Paramétrico del Sector $D \le G' < K F$ y Cierres de Cajas Residuales en Subcaso A

**Proyecto:** MILO — Cuadrados Mágicos de Cuadrados $3 \times 3$ (Nivel Triprimo $N_3$, Sección `8.166`)  
**Autor:** Guillermo Antonio Rojas Avilés — Honda, Tolima, Colombia ([https://cuadradosmagicos3x3.com/](https://cuadradosmagicos3x3.com/))  
**Identificador Lean 4:** `CuadradosMagicos3x3.Nivel3.Seccion8_166.colapso_cajas_residuales_SubcasoA_y_sector_D_le_Gp_c2_8_166`  
**Fuente en el proyecto:** `FORMAL_N3/CajasResiduales_C2_8_166.lean` (líneas 43–149)  
**Verificación formal:** Lean `4.36.0` + Mathlib (`0 sorry`, `0 sorryAx`, sin `native_decide`, solo axiomas estándar) + SymPy `1.14.0` (`ALL_OK`).

---

## Español

### Enunciado del Teorema #1571

1. **Colapso paramétrico ($K \ge 1$):** Si $D, G', F > 0$ cumplen $(F^2 + 1)^2 \le 4 D G'$, $D \le G'$ y $G' < K F$, entonces $F^2 + 1 \le 2 G'$, $F \le 2K - 1$, $D \le 2K^2 - K - 1$ y $G' \le 2K^2 - K - 1$.
2. **Especialización $K = 11$ y cierres en Subcaso A:**
   - **(2a)** En $D \le G' < 11F$: $F \le 21$, $D, G' \le 230$; si $D \ge 221$ y $F$ es impar, entonces $F = 21$ y $221 \le D \le 230$; si $D \ge 425$, contradicción.
   - **(2b)** En rama negativa ($25D < 209F$, $(F^2+1)^2 \le 4D^2$): $F \le 16$, $D \le 133$, luego contradicción si $D \ge 221$.
   - **(2c)** En Subcaso A cuadrático ($D^2 < 11F$, $F \le 1478$): $D \le 127$, luego contradicción si $D \ge 221$.
   - **(2d)** En Subcaso A con hipotenusa cuadrada compuesta ($D < 11F$, $D \ge 24\,521$, $F^8 n_D < 20\,080 D^5$, $n_D \ge 1$): contradicción.

### Motores estructurales certificados en este paquete

1. **Motor 1 (`optimalidad_universal_cota_parametrica_1571`):** Demuestra que para todo $K \ge 2$, la terna $(2K^2 - K - 1, 2K^2 - K - 1, 2K - 1)$ alcanza simultáneamente las tres cotas de (1).
2. **Motor 2 (`igualdad_exacta_punto_F21_D221_1571`):** Certifica la igualdad exacta $(21^2 + 1)^2 = 442^2 = 4 \cdot 221^2$ en $(221, 221, 21)$ y la cota $D \ge 213$ para $G' \le 230$.
3. **Motor 3 (`mejora_umbral_cuartico_D16259_1571`):** Mejora el umbral de cierre de (2d) desde $24\,521$ hasta el mínimo entero exacto **$D \ge 16\,259$** ($1479^3 = 3\,235\,225\,239 > 3\,233\,904\,080$).
4. **Motor 4 (`optimalidad_exacta_ramas_negativa_y_cuadratica_1571`):** Testigos fronterizos $(133, 16)$ para (2b) y $(127, 1478)$ para (2c).
5. **Motor 5 (`necesidad_hipotesis_1571`):** Contraejemplos exactos sin $D \le G'$ ($(245, 241, 22)$ en $K = 11$) y sin $n_D \ge 1$ ($n_D = 0$).

### Delimitación honesta del alcance

El Teorema `#1571` cierra incondicionalmente las cuatro ramas de Subcaso A y el sector $D \le G' < 11F$ para $D \ge 425$ en la Sección `8.166`. No cierra por sí solo la totalidad de $N_3$ ni resuelve el problema global $9/9$ para centros con $\omega(E) \ge 4$.

---

## English

### Statement of Theorem #1571

1. **Parametric collapse ($K \ge 1$):** For positive integers $D \le G' < K F$ with $(F^2 + 1)^2 \le 4 D G'$, we have $F^2 + 1 \le 2 G'$, $F \le 2K - 1$, and $D, G' \le 2K^2 - K - 1$.
2. **Specialization $K = 11$ and Subcase A closures:** Forces $F \le 21, D, G' \le 230$ (isolating $F = 21$ for odd $F$ when $D \ge 221$, closing $D \ge 425$), closes the negative branch ($F \le 16, D \le 133$), the quadratic Subcase A ($D \le 127$), and the composite square-hypotenuse branch ($D \ge 24\,521$).

### Highlights and Certified Structural Engines

- **Universal integer sharpness:** For every $K \ge 2$, $(2K^2-K-1, 2K^2-K-1, 2K-1)$ simultaneously attains all three bounds of Part (1).
- **Exact equality & sharpened threshold:** Certifies $(21^2+1)^2 = 4 \cdot 221^2$, sharpness witnesses $(133,16)$ and $(127,1478)$, and tightens the (2d) closure threshold from $24\,521$ down to the optimal $D \ge 16\,259$.
- **Honest scope:** Closes the residual Subcase A boxes in Section `8.166`; does not by itself close all of $N_3$ or $9/9$ for $\omega(E) \ge 4$.

---

## Contenido del paquete (12 archivos canónicos)

1. `Articulo_Cientifico_Teorema_1571.pdf` / `Articulo_Cientifico_Teorema_1571.tex`
2. `Demostracion_Completa_Teorema_1571.pdf` / `Demostracion_Completa_Teorema_1571.tex`
3. `README.md`
4. `Teorema1571ColapsoCajasSubcasoA.lean` (extracto fiel y autocontenido del Teorema `#1571`)
5. `Teorema1571ColapsoCajasSubcasoAVerificado.lean` (Motores 1–5 + `teorema_1571_maestro` + `#print axioms`)
6. `VERIFICACION_FINAL_LEAN.txt`
7. `verificacion_lean_registro.txt`
8. `lakefile.lean`, `lake-manifest.json`, `lean-toolchain`
