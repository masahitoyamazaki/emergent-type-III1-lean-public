# Emergent spacetime の Lean 形式化

2026-12-24 の原稿に対応した Lean プロジェクト。対象原稿は Gautam, Venken, Yamazaki, Zhang, "Emergent Spacetime as Emergent Type III₁: A Free-Fermion Study"。英語の概要は [README.md](README.md)。

**主定理 [EmergentSpaceTime.paper](EmergentSpaceTime/Paper.lean) が Lean で通った。** 有限粒子数の正規化トレースの極限から、超有限 II₁、第一交叉積の超有限 II∞、第二交叉積の超有限 III₁ までを一つの条件付き定理として記述した。数学的な前提は定理の引数や構造体のフィールドにある。

原稿の節に合わせて、条件付き定理を二つに分けている。

- **第 4 節:[time_evolution](EmergentSpaceTime/Paper.lean)。** 一粒子ハミルトニアン h についての仮定は、スペクトルが純粋に絶対連続(AC)であることと、スペクトルの点の差が ℝ で稠密(DenseDifferences)であることだけ。スケール不変性は使わない。混合性、エルゴード性、外部性、Sp(α) = Γ(α) = ℝ、第一交叉積が超有限 II∞ 因子で双対トレースが単位元で無限大になることを示す。
- **第 5 節まで:[paper](EmergentSpaceTime/Paper.lean)。** h のスペクトルが定数の差を除いてスケールフリー(ScaleFree)であることと、dilation の持ち上げ(Lift)を加え、トレースを倍率 exp(−2s) で変える流れと第二交叉積の III₁ 型を示す。

**具体的な CAR から全入力を構成する無条件の存在証明は未完成。** 標準理論を使う箇所に加え、表現や作用が同じ具体的モデルから来ることも入力に含む。Lean で検査した内容と、原稿へ適用するための前提は下記を参照。

## 運動学の無条件証明

**[EmergentSpaceTime.kinematics](EmergentSpaceTime/Kinematics.lean) は仮定なしの定理。** 入力は 0 < ν < 1 だけで、構造体や密度の仮定を受け取らない。主張は次のとおり。

- Pascal 塔の各段 Blocks k から、具体的な von Neumann 環(mathlib の GNS 表現の二重可換子)への単位的 * 準同型があり、Pascal 埋め込みと整合する。
- 真空ベクトルによる汎関数はこの環上でトレースで、各段では state ν に一致する。
- この環は因子で、単位元は有限射影、次元は無限(本プロジェクトの IIone)。
- 弱作用素位相で、有限次元 * 部分環の増大列の和が稠密(Hyperfinite)。
- 充填率が ν に収束する任意の列 N(m) について、N 粒子セクターの正規化トレースがこのトレースに収束する。

構成と証明は以下のファイルにある。

| ファイル | 内容 |
|---|---|
| [Model](EmergentSpaceTime/Model.lean) | ブロックの有界列の C* 環、最終的に整合する列の閉包、超フィルター極限による状態。商は取らず、最終的に 0 の列は GNS で消える |
| [VNDensity](EmergentSpaceTime/VNDensity.lean) | von Neumann の稠密性定理(有限個のベクトル上での近似)。増幅と直交射影による証明 |
| [Bicommutant](EmergentSpaceTime/Bicommutant.lean) | GNS 表現の像が二重可換子で WOT 稠密であること、トレース的な状態から二重可換子上のトレース的 GNS データを得ること。稠密性は仮定しない |
| [Extremal](EmergentSpaceTime/Extremal.lean) | state ν の端点性。整合するトレース的汎関数の族が L² で抑えられれば state ν の定数倍。Pascal グラフ上の L² 有界な調和関数が定数であることから従う |
| [Kinematics](EmergentSpaceTime/Kinematics.lean) | 上記の組み立てと因子性の証明 |

因子性は時間発展を使わない。中心元 z に対し a ↦ τ(z ι(a)) が上の端点性の仮定を満たすことから z がスカラーになる。原稿の置換による分散評価とは別の証明で、原稿が Vershik–Kerov として引用している端点性を直接示した形になる。

残る注意点。

- Blocks と pascal は占有数基底の行列ブロックと、基底の番号付けを選択公理で選んだ埋め込みで定義されている。CAR の生成消滅演算子 a(f) から GICAR を構成して同一視する部分は形式化していない。
- IIone と Hyperfinite は本プロジェクトの述語のままで、II₁ 型の標準的な定義との同値性は示していない。今回の環は実際の von Neumann 環で、位相は WOT を明示している。
- 条件付き主定理 time_evolution と paper は [Concrete](EmergentSpaceTime/Concrete.lean) の time_evolution_concrete と paper_concrete で具体的な環 Rν(上の von Neumann 環に WOT を入れたもの)に特殊化した。ι、embed、trace、dense は仮定から消え、結論の IIone と Hyperfinite は Rν についての主張になる。時間発展以降の入力(Modes、QuasiFree、AC、Dynamics、DenseDifferences または ScaleFree、Lift、SpectralTheory、SpectralSubspaces、Crossed 以降)は従来どおり仮定。

## 検証済みの状態と実行方法

- Lean 4.27.0、mathlib のコミット a3a10db0e9d66acbebf76c5e6a135066525ac900。バージョンは [lean-toolchain](lean-toolchain) と [lakefile.toml](lakefile.toml) に固定。
- 全モジュールを個別にコンパイル後、[一括 import](EmergentSpaceTime.lean) と [Audit.lean](Audit.lean) を実行済み。67 件の [公理検査の出力](audit-results.txt) を保存した。sorry、admit、独自の axiom 宣言はない。検査結果は propext、Classical.choice、Quot.sound の範囲内。
- 公理検査は定理の引数の正しさや、全ての仮定を満たすモデルの存在を保証しない。まず Paper.lean の paper の型を読み、必要な構造の定義をたどること。

新しい環境では次を実行する。

```sh
lake update
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean SoundnessChecks.lean
```

コンパイル済みの mathlib を含む Lake packages が既にある場合、再ダウンロードせずに全ソースを再検証するには、このリポジトリの最上位で次を実行する。

```sh
./check.sh /path/to/.lake/packages
```

[check.sh](check.sh) は依存順に lean -o を実行し、最後に一括 import と公理検査を行う。ビルド先はこのプロジェクト内の .lake/build/lib/lean。既存の mathlib には書き込まない。

## 原稿との対応

| 原稿のラベル | Lean のファイル | 証明したこと |
|---|---|---|
| prop:half_line | [HalfLine](EmergentSpaceTime/HalfLine.lean) | スカラー可換子から具体的な von Neumann 環が B(H) となること、二つの光線区間の閉包の分離、split とテンソル積の安定性からの結論 |
| lem:largeN | [Base](EmergentSpaceTime/Base.lean), [Finite](EmergentSpaceTime/Finite.lean), [Filling](EmergentSpaceTime/Filling.lean) | 占有数基底での次元とブロック行列のトレース、下降階乗による極限、複素数値の有限和の収束。N(m) = ⌊νm⌋ の場合も証明 |
| lem:quasifree | [State](EmergentSpaceTime/State.lean), [Pascal](EmergentSpaceTime/Pascal.lean), [QuasiFree](EmergentSpaceTime/QuasiFree.lean) | 有限状態の規格化・線形性・正値性・忠実性・巡回性、密度行列と Gibbs 重み、1 モード追加の単射な単位的 * 準同型、整合性。準自由状態の Wick 公式から 2n 点関数、ユニタリ不変性、混合性用の行列式 |
| prop:II1 | [GNS](EmergentSpaceTime/GNS.lean), [Modes](EmergentSpaceTime/Modes.lean), [Types](EmergentSpaceTime/Types.lean) | 局所ブロックの単射性と無限次元性、有限個のモード上の等長写像の延長、局所共役と混合性による因子性、単位射影の有限性、超有限性 |
| lem:mixing, cor:ergodic | [Mixing](EmergentSpaceTime/Mixing.lean), [Continuity](EmergentSpaceTime/Continuity.lean), [GNS](EmergentSpaceTime/GNS.lean) | Riemann–Lebesgue 補題と行列式の極限、時間に一様な稠密部分空間からの拡張、強連続性、固定元・周期元のスカラー性、全ての非零時刻での外部性 |
| lem:spectrum | [Frequencies](EmergentSpaceTime/Frequencies.lean), [Spectrum](EmergentSpaceTime/Spectrum.lean) | スペクトル台の狭い f, h による波束 a*(f)a(h) が零でないこと(2 ノルムを Wick 公式から計算)、エネルギー差の稠密性と Arveson スペクトルの閉性から Sp(α) = ℝ、エルゴード性から Connes スペクトルも ℝ であること |
| 定数シフトの注意(第 4 節、第 5 節) | [Frequencies](EmergentSpaceTime/Frequencies.lean) | ゲージ変換が電荷 0 の語に自明に作用し、h と h + c が同じ時間発展を与えること。スペクトルが ℝ または [c,∞) なら差が稠密であること |
| lem:dilation | [Dilation](EmergentSpaceTime/Dilation.lean), [Bogoliubov](EmergentSpaceTime/Bogoliubov.lean) | 対数エネルギー座標での L² ユニタリ群と強連続性、非有界乗算作用素のグラフと時間発展の変換、第二量子化の群準同型による共変性 |
| prop:theta | [Regular](EmergentSpaceTime/Regular.lean), [LogRegular](EmergentSpaceTime/LogRegular.lean), [ScaleContinuity](EmergentSpaceTime/ScaleContinuity.lean), [Crossed](EmergentSpaceTime/Crossed.lean) | 正則表現の生成元、二重可換子、W のノルム・合成・強連続性、交叉積への延長の群法則。スペクトル射影から倍率 exp(−2s) を決定。正元のトレースには無限大も許す |
| thm:IIinf | [Crossed](EmergentSpaceTime/Crossed.lean), [Types](EmergentSpaceTime/Types.lean), [Duality](EmergentSpaceTime/Duality.lean) | 双対作用を使った因子性、非零有限射影、双対トレースが単位元で無限大であること、Takesaki 双対性による I 型の排除 |
| thm:III1 | [Main](EmergentSpaceTime/Main.lean), [Paper](EmergentSpaceTime/Paper.lean) | 双対重みのモジュラー群の係数 −2、連続コアと元の環の因子性、半有限性の排除、三段階の接続 |
| App: IHO | [Oscillator](EmergentSpaceTime/Oscillator.lean) | 非可換な二次式の回転、対数座標でのノルム変換・逆変換・平行移動、偶奇分解と規格化 |

## 原稿と異なる証明

因子性には時間発展の混合性を先に使った。有限個のモードとその時間発展像が張る有限次元空間で等長写像を延長する。各単項式ごとに異なるユニタリで移せれば、中心元との相関は一定なので混合性から因子性が従う。固定基底の有限切断が時間発展で不変という仮定は置かない。この証明は原稿の運動学的な命題に混合する補助作用を追加した形になる。

lem:spectrum と thm:IIinf は原稿と同じ論法になった。Takesaki 双対性の部分では、I 型なら双対交叉積が自明でない中心元をもつことを直接示しており、テンソル積への同型は使わない。

## 方針:論文固有の部分を証明し、標準的な定理は仮定する

この形式化の目的は、原稿固有の論証を機械検証すること。作用素環論の標準的な定理は、名前のついた仮定として明示して使う。現状の区分は次のとおり。

**原稿固有の論証(Lean で証明済み)**

| 原稿 | 内容 | 状態 |
|---|---|---|
| lem:largeN | 正規化トレースの大 N 極限 | 無条件 |
| prop:II1 | 極限トレースの GNS 環が超有限 II₁ 因子 | 無条件(kinematics) |
| lem:mixing, cor:ergodic | Wick 公式と絶対連続スペクトルから混合性、エルゴード性、外部性 | Wick 公式とスペクトル定理を仮定して証明 |
| lem:spectrum | エネルギー差の稠密性から Arveson・Connes スペクトルが全実数 | Arveson スペクトルの基本性質を仮定して証明 |
| lem:dilation | 対数エネルギー座標での dilation と時間発展の交換関係 | 一粒子レベルは無条件。第二量子化は仮定 |
| prop:theta | θ の群法則とトレースの倍率 exp(−2s) | 延長の存在・一意性と双対トレースを仮定して証明 |
| thm:IIinf | 第一交叉積が II∞ 因子 | Connes–Takesaki、双対トレース、Takesaki 双対性を仮定して証明 |
| thm:III1 | 第二交叉積が III₁ | 双対重みの公式と Takesaki 双対性を仮定して証明 |

**仮定している標準的な定理(構造体のフィールド)**

| Lean の仮定 | 内容 | 文献 |
|---|---|---|
| AC | 自己共役作用素のスペクトル定理(絶対連続な場合の Fourier 表示) | 標準 |
| SpectralTheory | Arveson スペクトルの対称性、共役・再パラメータ化での関手性、一点台なら自明 | Arveson 1974、Connes 1973 |
| SpectralSubspaces | Arveson スペクトルが閉で、零でない a*(f)a(h) の属するスペクトル部分空間と交わること | Arveson 1974 |
| Crossed | 交叉積の共変表現、双対作用の固定点、Connes スペクトルと中心の関係 | Connes–Takesaki 1977 |
| Extension | 共変な自己同型の交叉積への延長と、生成元による一意性 | 標準 |
| DualTrace, TraceTheory | 双対トレースと Plancherel 公式、因子上のトレースの一意性、トレース有限な射影の有限性。測度は dE/2π でなく dE で規格化 | Takesaki、Murray–von Neumann |
| DualCrossed | 双対作用による交叉積と Takesaki 双対性、I 型因子への ℝ の作用がユニタリ表現で実装されること | Takesaki 1973 |
| Core, Second | 双対重みのモジュラー群(Connes コサイクルによる公式)、連続コア | Connes 1973、Haagerup、Connes–Takesaki 1977 |
| Duality | Takesaki 双対性、半有限因子のコア | Takesaki 1973 |
| amenable₁, amenable₂ | 実数群による交叉積が超有限性を保つ | Connes 1976 |

**標準的だが定理名のつかない入力(モデルの構成)**

- Modes、QuasiFree、Dynamics、Lift は、Rν が CAR の語で生成され、極限トレースが二点関数 ν の準自由状態であり、一粒子ユニタリが Rν の自己同型に持ち上がる、という内容。教科書的な事実(Bratteli–Robinson 第 5 章)だが、Blocks にモードの構造がないため導出していない。原稿の lem:quasifree の Wick 公式はここに入る。その証明の中身である密度行列と Gibbs 重みの計算は State.lean で検証済み。
- 仮定の全体を同時に満たすモデルの存在は検査していない。仮定どうしが矛盾していれば定理は空虚に成り立つので、この点は機械検証の保証の外にある。

## 仮定と残る作業

本体の paper は抽象環、表現、作用のデータを受け取る。次のうち既知定理の一般形は外部入力として残せる。個別のデータを同じ具体的モデル上で実現する段階には未形式化の作業がある。

- **有限 CAR と GNS**。Modes.fock は有限 Fock 表現と第二量子化、GNS はトレースの巡回性と単射な GNS 写像、Dynamics は実装ユニタリと稠密性を受け取る。Pascal 埋め込みと整合な状態は証明済み。C* 帰納極限を実際に構成し、同じ GNS 表現に入る ι、embed、trace、dense を一括して得る箇所は入力。
- **準自由状態とスペクトル表示**。QuasiFree は通常順序と二つの平衡単項式に対する Wick 公式、AC はスペクトル定理による二方向の Fourier 表示。有限 Gibbs 状態の極限がこの Wick 公式を満たすこと、同じ一粒子作用から AC と Lift が得られることは入力。係数 ν−1 は消滅演算子が先に現れる縮約に対応する。
- **作用素環**。SpectralTheory は Arveson 理論の基本性質、Crossed は共変表現と Connes–Takesaki の核定理および双対固定点定理。Extension は共変な自己同型の延長と生成元による一意性。W の具体計算は別に検証済みだが、L² 上の正則表現の二重可換子から Extension の全フィールドを組み立てる部分は未接続。
- **重みと型分類**。DualTrace、TraceTheory は双対トレース、Stone の関数計算、Plancherel 公式、トレースの一意性、射影の有限性に関する入力。Second、Core、Duality は双対重みの公式、中心上のモジュラー作用、Takesaki 双対性、半有限因子のコアに関する入力。amenable₁、amenable₂ は実数群による交叉積が超有限性を保つという結果。III₁ は連続コアが因子という判定を採用した。Haagerup の一意性による特定の標準因子との同型写像は構成していない。
- **型と位相**。主定理の R、N、M、C は抽象的な複素 * 環。Hyperfinite の位相は弱作用素位相を意図するが、型自体からこの位相や von Neumann 環であることは強制されない。実際の VonNeumannAlgebra と弱作用素位相への特殊化が必要。HalfLine.global は mathlib の具体的な VonNeumannAlgebra を使用。
- **半直線と IHO**。真空の既約性、カイラルネットの型と split 性、テンソル積の安定性は入力。振動子ではメタプレクティック表現、自己共役閉包と境界条件、Mellin・Fourier 変換を一つのスペクトル分解へまとめる部分は未接続。物理的な解釈・予想は定理としていない。

具体的なトレース付き表現の構成は Kinematics.lean で完了し、Concrete.lean で主定理に接続した。次の課題は、Rν 上に時間発展を構成して Modes、QuasiFree、Dynamics を供給すること。その後、正則表現と Extension の接続を行う。既存の定理を使うときもこの区別を保つ。

## AI ツールの使用

Lean のコードは、著者の指示のもとで AI コーディングアシスタント(OpenAI Codex と Anthropic Claude Code)が書いた。正しさは Lean のカーネルが保証するもので、アシスタントが保証するものではない。証明されているのは、`kinematics` と `paper_concrete` の主張に書かれていることだけである。

著者は Lean のコードを一行ずつは確認していない。特に、形式的な主張と仮定が論文の主張と仮定を忠実に表していることは、Lean のカーネルでは保証されない。この対応はこの README に書いてあるが、独立には検証されていない。論文の結果はこの形式化に依存しない。
