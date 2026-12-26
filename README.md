# Criador de Legendas (Extrator e Tradutor para .SRT)

Aplicação Desktop em Python/Tkinter para extrair legendas embebidas em ficheiros de vídeo (`.mkv`, `.mp4`, `.avi`, `.mov`, `.webm`, `.ts`, etc.) para formato `.srt` e traduzi-las automaticamente para **Português Europeu (`-pt.srt`)**, preservando rigorosamente os tempos (*timestamps*) originais.

## Funcionalidades

- **Seleção por Pasta**: Escolhe uma pasta (com opção para incluir subpastas) e permite selecionar/desmarcar individualmente os vídeos a processar, indicando se já possuem legendas extraídas ou traduzidas.
- **Preservação Exata dos Tempos**: Extrai diretamente as faixas de texto embebidas (`SubRip/SRT`, `ASS/SSA`, `WebVTT`, `mov_text`, etc.) mantendo os tempos originais ao milissegundo.
- **Limpeza Total de Formatação**: Remove automaticamente tags HTML (`<i>`, `<b>`, `<font>`, etc.) e códigos de posicionamento/estilo (`{\an8}`, etc.), deixando apenas o texto puro.
- **Tradução Automática para Português Europeu (`-pt.srt`)**:
  - **Conversão de Medidas para Sistema Métrico**: Converte automaticamente pés, polegadas, jardas, milhas, libras e °F para metros, centímetros, quilómetros, quilos/toneladas e °C arredondados de forma natural.
  - **Proteção de Nomes Próprios**: Mantém nomes de locais e personagens intactos (lista editável diretamente na interface gráfica).
  - **Validação Linha-a-Linha**: Re-traduz automaticamente qualquer frase que o servidor devolva vazia, evitando perda de blocos de legenda.
- **Tradução em Lote de `.SRT` Existentes**: Permite traduzir ficheiros `.srt` já presentes na pasta sem voltar a extrair os vídeos.

## Download do Executável (Windows)

Pode transferir o executável autónomo (`Extrator_Legendas.exe`, que já inclui Python e FFmpeg embutidos) diretamente na secção **[Releases](https://github.com/filgueira/CriadorDeLegendas/releases)** deste repositório.

## Executar a partir do Código-Fonte

1. Instalar as dependências:
   ```bash
   pip install -r requirements.txt
   ```
2. Abrir a interface gráfica:
   ```bash
   python extrator_legendas.py
   ```
   Ou fazer duplo clique em `Iniciar_Extrator.bat` (Windows).

### Modo de Linha de Comandos (CLI)

```bash
python extrator_legendas.py "caminho/para/video.mkv"
python extrator_legendas.py "caminho/para/pasta_de_videos"
python extrator_legendas.py "caminho/para/legenda.en.srt"
```

## Gerar o Executável (.exe)

```powershell
python -m PyInstaller --noconfirm --onefile --windowed --collect-data imageio_ffmpeg --copy-metadata imageio_ffmpeg --distpath "." --name "Extrator_Legendas" extrator_legendas.py
```
