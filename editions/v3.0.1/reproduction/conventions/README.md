# hi_class nKGB convention check

This check compares the scalar gradient numerator q = D c_s² reconstructed from the public hi_class nKGB background output with the solver's printed cs2num. The fixture is the shift-symmetric tracker with gravity_model = nkgb and parameters_smg = (4e-5, 2, 0). The solver shoots for closure with Omega_smg = −1 and sets Omega_Lambda and Omega_fld to zero. The checker verifies the printed unit Planck mass, zero Planck-mass running and luminal tensor speed on the selected nodes. The comparison is a single benchmark for these conventions.

The reconstruction uses q = d b/d ln(a) + (1 + ε)b − b²/2 + 3(ρ_smg + p_smg)/H², where b is the printed braiding_smg and ε = d ln(H)/d ln(a). The native conformal-time braiding derivative becomes d b/d ln(a) after division by aH. The density and pressure columns are in CLASS units, with physical densities and pressures divided by 3M_Pl².

- **Finite differences.** Sort the complete table by a and apply NumPy's default gradient to log(H) as a function of log(a). Then select nodes in 1/3 − 10⁻⁹ ≤ a ≤ 1 + 10⁻¹². The error is |q_reconstructed − cs2num| / max(|cs2num|, 10⁻¹²). The endpoint at z = 0 uses the one-sided finite difference.
- **Raychaudhuri.** Read decimal tokens at 48-digit working precision on printed nodes with 0 ≤ z ≤ 2. Sum photons, ultrarelativistic species, baryons, CDM and the scalar component for ρ_total. Sum one third of the photon and ultrarelativistic densities and the scalar pressure for p_total. Compute ε = −3(ρ_total + p_total)/(2H²) and compare q with native cs2num using |q_reconstructed/cs2num − 1|. This path does not difference H.

Both comparisons report statistics over printed grid nodes. They make no interpolation or continuum error claim. The reconstruction uses the solver's printed conformal braiding derivative in both cases.

## Reference replay

A fresh one-CPU run with GCC/G++ 16.2.1, GNU make 4.4.1 and NumPy 2.5.5 generated six output files. The background table contains 3,000 rows, of which 103 lie on the selected grid from z = 0 to 1.993358405426. The finite-difference residual had median 1.28116×10⁻⁵ and maximum 6.11376×10⁻³ at z = 0. The Raychaudhuri residual had median 2.11008×10⁻¹³ and maximum 5.53897×10⁻¹³ at z = 1.466781656354.

The background SHA-256 is b1d7a7de9ca214dd5cef4a7219cc44f42fe49eece7912843f77e23ed6a4a3f09. The source archive SHA-256 observed in this run is 1b2f6d12af9895ef5d044348f9f6e200c1ef68f9fbc3201d4f43acb2b489670d. The public input and checker are sufficient to generate a fresh table locally.

## Replay from source

Run from this recipe directory on Linux with Python, NumPy, curl, GNU C/C++, GNU make and taskset. Choose an allowed logical CPU for CPU below. Generated solver output is local to the temporary working directory. Bitwise results can depend on the compiler and host.

~~~sh
set -eu
revision=b425aef17d566429e8cf189ed47d81f5fa84594e
recipe_dir=$PWD
CPU=0
stage=$(mktemp -d)
curl -fLsS "https://codeload.github.com/hiclass-code/hi_class_public/tar.gz/$revision" -o "$stage/source.tar.gz"
tar -xzf "$stage/source.tar.gz" -C "$stage"
(
    cd "$stage/hi_class_public-$revision"
    printf '%s\n' '08341626059f2bea548d24067cbfa7cdf4cc20c868ee127ff525bf4eeb39f1a2  gravity_models/nkgb.ini' | sha256sum -c -
    nice -n 10 taskset -c "$CPU" make -j1 class 'OPTFLAG=-O3' 'OMPFLAG=-pthread' > "$stage/build.log" 2>&1
    mkdir -p output
    OMP_NUM_THREADS=1 nice -n 10 taskset -c "$CPU" ./class gravity_models/nkgb.ini > "$stage/run.log" 2>&1
    nice -n 10 taskset -c "$CPU" python -B "$recipe_dir/check.py" output/nkgb_background.dat
)
~~~

[Pinned source](https://github.com/hiclass-code/hi_class_public/tree/b425aef17d566429e8cf189ed47d81f5fa84594e) · [Pinned fixture](https://github.com/hiclass-code/hi_class_public/blob/b425aef17d566429e8cf189ed47d81f5fa84594e/gravity_models/nkgb.ini) · [Output column definitions](https://github.com/hiclass-code/hi_class_public/blob/b425aef17d566429e8cf189ed47d81f5fa84594e/gravity_smg/background_smg.c#L954-L1058)
