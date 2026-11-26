# ckmp
C Kitty Music Player. ckmp is a simple lightweight local music player. ITS ENTIRELY VIBECODED (except readme). 

Its a single-file TUI music player made in C language, designed for Kitty and Linux. 

- Scans **only the directory you launch it in** (you can also define where it scans with options (explained below)).
- Ignores non-audio files.
- You navigate through music with arrows or Scroll Wheel.
- `Enter` plays the selected track.
- `Left/Right` seeks -/+10 seconds.
- `Space` pauses/resumes.
- `v` raises volume by 1%, `c` lowers it by 1%.
- `r` toggles randomizer/shuffle - basically it randomizes tracks in current tracklist
- `n` plays the next track, `p` plays the previous track. When shuffle/randomizer whatever you wanna call it is on then you shuffle through shuffled playlist if its off then it just skips to another track on tracklist.
- `q` quits.
- Embedded cover art is extracted with FFmpeg and rendered directly with the **Kitty graphics protocol**.
- The cover scales when the terminal is resized.
- Uses your terminal's existing foreground/background/default styling; it does not set a color theme.
- Animated wave progress bar while audio is playing; straight bar when paused/stopped.
- If you're stuck on something then `h` opens help menu inside of ckmp.
- `/` launches options menu

<img width="1919" height="1080" alt="ckmpmain" src="https://github.com/user-attachments/assets/aa70d04e-7ead-4364-9346-a00502ca61ca" />

## ckmp commands

Adding a folder to tracklist
```text
folder + folder-name
```

Removing/Excluding a folder from tracklist
```text
folder - folder-name
```

Adding subfolders
```text
folder 2
```
adds 2 subfolders and if you type 0 then its just the current folder

Adding a file to tracklist
```text
folder + filename.mp3
```
or you can also
```text
folder + file*
```
same goes with removing and excluding files from tracklist only just with `-` instead of `+` 

Searching
```text
search name
```
just searches name in the tracklist and moves you there, as simple as that.

<img width="1919" height="1080" alt="searchbar" src="https://github.com/user-attachments/assets/40f0c87f-3b19-4462-bf3e-3e0ac1866e98" />


**Presets**

Presets are basically premade commands that you would have to type and they're separated by comma, for example, one of my current preset is 

```text
folder + ~/Music/ 3, folder - ~/Music/nightcore/
```
and this just adds to tracklist all musics from folder Music with 3 layers of subfolders and excludes nightcore folder 



Adding preset
```text
preset add name
```
Removing preset
```text
preset remove name
```

Loading preset
```text
preset load name
```

or simply type the name of the preset 
```text
name
```

<img width="1919" height="1080" alt="ckmphelp" src="https://github.com/user-attachments/assets/a3be71b1-7c75-4e34-b6db-1ee5061688fd" />


## Artist-aware music list

ckmp tries to avoid repeating the same artist on every row. (you can compile without this (below))

**Example:**
For filenames such as 
```text
Artist - Music1.mp3
Artist - Music2.mp3
Artist - Music3.mp3
Artist - Music4.mp3
```
it will recognize `Artist` as and set it as a header and will display you 

```text
Music1.mp3
Music2.mp3
Music3.mp3
Music4.mp3
```
## Dependency

Runtime dependency: **FFmpeg only**. On Arch Linux, the official `ffmpeg` package provides `ffmpeg`, `ffprobe`, and `ffplay`.

```sh
sudo pacman -S ffmpeg
```

You also need a C compiler to build it (`gcc`/`clang`; normally available via your build toolchain).




## Build

First, you have to clone repository:
```sh
git clone https://github.com/Blendehr/ckmp.git
cd ckmp
```

then simply:
```sh
make
```

Or without make:

```sh
cc -O2 -std=c11 -Wall -Wextra -Wpedantic -o ckmp ckmp.c
```

To compile without the artist-aware filename/prefix formatting (showing plain filenames instead):

```sh
make clean && make artist_aware_list=0
```

Or without make:

```sh
cc -O2 -std=c11 -Wall -Wextra -Wpedantic -DNO_ARTIST_AWARE_LIST -o ckmp ckmp.c
```

Run it in a music directory:

```sh
cd ~/Example/music
./ckmp
```

Or point it at a directory:

```sh
./ckmp ~/Example/music/
```

Install system-wide:

```sh
sudo make install
```

Then:

```sh
ckmp
```

## Help

```sh
ckmp -help
```

prints the controls and command-line usage without launching the TUI. `--help` and `-h` work too.

## Remove ckmp

If `ckmp` is installed somewhere your user can write to:

```sh
ckmp -remove
```

It asks first:

```text
Are you sure you want to remove ckmp ? (Y/N)
```

Only `Y`/`y` removes the executable. Any other answer cancels. If you installed it system-wide in `/usr/local/bin`, run:

```sh
sudo ckmp -remove
```

There are no ckmp config/state files, so removing the executable removes the whole installed program (well only if you didnt add presets yourself).

## Notes

Playback uses an FFmpeg-only PCM pipeline: `ffmpeg` decodes to raw stereo PCM, ckmp applies its own live gain stage, and `ffplay -nodisp` outputs the audio. The raw PCM input is declared with `-ch_layout stereo` for current FFmpeg/ffplay releases. Volume changes are sent directly to that gain stage and ramp over about 8 ms, so `v`/`c` do **not** restart playback. The PCM feeder keeps roughly a 55 ms anti-stutter cushion and paces against an absolute monotonic clock instead of sleeping after every tiny chunk. This avoids starving `ffplay` when the Linux scheduler wakes the pump a little late while still keeping volume changes responsive. The current volume percentage is always shown beside the progress timer. Seeking still rebuilds the playback pipeline at the new position, so seeking can have a small gap. Pause/resume stops/continues the decoder, gain pump, and player without restarting them.

Artwork is sent using Kitty's native graphics escape protocol, not sixel and not a separate image-viewer library. If you run `ckmp` outside Kitty, playback/UI still work but artwork is omitted.

Supported filename extensions currently include MP3, FLAC, WAV, OGG/OGA, Opus, M4A, AAC, ALAC, WMA, APE, AIFF/AIF, AC3, DTS, and MKA.
