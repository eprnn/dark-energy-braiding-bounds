# Exact local rolling crossings

Each example solves the positive-canonical model \(G_2=\alpha X-V(\phi)\), \(G_3=\gamma X\) with \(\alpha=1\), \(M=1\), and separately conserved dust. The metric, braiding and scalar-speed conventions are those stated in [README.md](README.md). The source equations are the homogeneous Friedmann and scalar relations and the Bellini–Sawicki short-wavelength scalar sound speed. The initial conditions below are constructed examples. [Wolf, Ferreira and García-García, Eqs. (2), (7)–(9), (11) and (A6)](https://arxiv.org/html/2509.17586v3) · [Bellini and Sawicki, §3.3](https://arxiv.org/html/1404.3713v3#S3.SS3)

## Background system and local existence

Take \(v=\dot\phi\), \(V(\phi)=V_0+m^2\phi^2/2\), and \(a(0)=1\). Let \(J_\phi=\alpha v+3\gamma Hv^2\) denote the current in the homogeneous scalar equation. This current is distinct from the normalized acceleration term \(J\) in [README.md](README.md). The density and pressure are

\[
\rho_\phi=\alpha v^2/2+V+3\gamma Hv^3,\qquad
p_\phi=\alpha v^2/2-V-\gamma v^2\dot v.
\]

On a rolling solution, scalar conservation is equivalent to \(\dot J_\phi+3HJ_\phi+V_{,\phi}=0\). To see this, differentiate \(\rho_\phi\) and add \(3H(\rho_\phi+p_\phi)\). The result is \(v\) times the left-hand side of the current equation. Raychaudhuri and the current equation are linear in \(\dot H,\dot v\):

\[
\begin{pmatrix}
2&-\gamma v^2\\
3\gamma v^2&\alpha+6\gamma Hv
\end{pmatrix}
\begin{pmatrix}\dot H\\\dot v\end{pmatrix}
=
\begin{pmatrix}
-\rho_m-\alpha v^2-3\gamma Hv^3\\
-3HJ_\phi-V_{,\phi}
\end{pmatrix}.
\]

The remaining equations are \(\dot\phi=v\), \(\dot\rho_m=-3H\rho_m\), and \(\dot a=Ha\). Inverting the matrix gives a smooth vector field wherever its determinant is nonzero. The script checks the current equation, Raychaudhuri, scalar conservation, and \(d(3H^2-\rho_m-\rho_\phi)/dt=0\) as symbolic identities of that flow. It also evaluates the same \(q\) from the original sound numerator and the eliminated enthalpy identity.

Each initial point has a strictly positive determinant, satisfies the Friedmann constraint, and has \(H,v,\rho_m,\rho_\phi>0\). Local existence and uniqueness for a smooth ordinary differential equation then give a solution in a neighborhood of \(t=0\). The constraint stays satisfied by the derivative identity. All three examples have exact \(h(0)=0\), \(\dot h(0)>0\), and \(\rho_\phi(0)>0\). Thus \(w_\phi\) rises through \(-1\). Continuity keeps \(0<b<2\), \(D,q>0\), \(|b|/q<0.04\), and \(c_s^2>1\) on a sufficiently small neighborhood. This local argument supplies no fixed redshift range.

## Replayed rational data

All three use \(H(0)=1\) and \(\rho_m(0)=9/10\). Each line gives the remaining initial data and the resulting \(\dot h\), realized ratio, and sound speed squared. The full exact values are in [local_crossing.json](local_crossing.json).

- **GPT-6.2 Astra.** \(v=1/10\), \(\gamma=1\), \(m^2=-1\), \(\phi=4913/2000\), and \(V_0=40873569/8000000\). At the crossing, \(\dot h=42853/320030\), \(|b|/q=2000/79999\), and \(c_s^2=79999/32003\).
- **Claude Opus 5.5.** \(v=3/10\), \(\gamma=5/27\), \(m^2=100\), \(\phi=-3771/40000\), and \(V_0=51/25-50\phi^2\) evaluated at the initial field value. The exact values reproduce the local design before any numerical time stepping. At the crossing, \(\dot h=16213/10670\), \(|b|/q=400/25599\), and \(c_s^2=8533/3201\).
- **Gemini 4 Neon.** \(v=1\), \(\gamma=1/10\), \(m^2=24137569/104000\), \(\phi=-520/4913\), and \(V_0=0\). At the crossing, \(\dot h=2448691/88400\), \(|b|/q=20/799\), and \(c_s^2=47/19\).

Run `python3 -B -W error local_crossing.py` after installing [requirements.txt](requirements.txt). It returns exact rational strings without an ODE solver or input downloads. The whole-package replay compares this output byte for byte with the deposited JSON. Lean checks the separate W and W2 implications. The symbolic script checks the covariant local examples, and the existence step uses the smooth ODE theorem above.
